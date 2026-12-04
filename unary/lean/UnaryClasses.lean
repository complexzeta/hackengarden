import UnarySparse
import UnarySearch

namespace UnaryGarden.Classes
open NormalGarden Compiler Source Cost GardenQBF Hackengarden

inductive Outcome | N | P | L | R deriving DecidableEq, Repr

def belongs (g : Position) : Outcome → Prop
  | .N => Win g ∧ Win (flip g)
  | .P => ¬Win g ∧ ¬Win (flip g)
  | .L => Win g ∧ ¬Win (flip g)
  | .R => ¬Win g ∧ Win (flip g)

theorem outcome_classes (q : SparseQ) (ne short) :
    let g := (sparseProgram q ne short).value.position
    (belongs g .N ↔ q.True) ∧ (belongs g .R ↔ ¬q.True) ∧
    (belongs (flip g) .L ↔ ¬q.True) := by
  let g := (sparseProgram q ne short).value.position
  obtain ⟨l,r,_⟩ := sparse_reduction q ne short
  have twice : flip (flip g)=g := rfl
  change (belongs g .N ↔ _) ∧ (belongs g .R ↔ _) ∧ (belongs (flip g) .L ↔ _)
  change (Win g ↔ q.True) at l; change Win (flip g) at r
  simp only [belongs,twice,r,l,and_true,true_and]

def pruneT : List Nat → List Nat → Work (List Nat × List Nat)
  | [],bs => ⟨([],bs),1⟩
  | a::as,bs =>
    if a∈bs then
      let r := pruneT as (bs.erase a); ⟨r.value,r.ticks+8*bs.length+6⟩
    else
      let r := pruneT as bs; ⟨(a::r.value.1,r.value.2),r.ticks+8*bs.length+6⟩

theorem prune_time (ps bs : List Nat) : (pruneT ps bs).value=prune ps bs ∧
    (pruneT ps bs).ticks≤1+ps.length*(8*bs.length+6) := by
  induction ps generalizing bs with
  | nil => simp [pruneT,prune]
  | cons a as ih =>
    by_cases h : a∈bs
    · obtain ⟨eq,lt⟩ := ih (bs.erase a)
      have len : (bs.erase a).length≤bs.length := (List.erase_sublist ..).length_le
      have mul := Nat.mul_le_mul_left as.length (show 8*(bs.erase a).length+6≤8*bs.length+6 by omega)
      simp only [pruneT,prune,if_pos h,eq,List.length_cons,Nat.succ_mul as.length,true_and]; omega
    · obtain ⟨eq,lt⟩ := ih bs
      simp only [pruneT,prune,if_neg h,eq,List.length_cons,Nat.succ_mul as.length,true_and]; omega

def previousT (g : Position) : Work Bool :=
  let p := pruneT g.opposite g.own
  ⟨p.value.1.isEmpty && p.value.2.isEmpty && decide (nim g.heaps=0),p.ticks+4*g.heaps.length+5⟩

theorem previous_polynomial (g : Position) :
    ((previousT g).value=true ↔ belongs g .P) ∧
    (previousT g).ticks≤(Space.unarySize g)*(8*Space.unarySize g+10)+6 := by
  have h := prune_time g.opposite g.own
  constructor
  · cases g with
    | mk ps bs hs => simpa only [previousT,h.1,Physical.isP,belongs,GardenQBF.flip] using Physical.isP_correct ps bs hs
  · let s := Space.unarySize g
    have cap : g.opposite.length≤s ∧ g.own.length≤s ∧ g.heaps.length≤s := by
      dsimp [s,Space.unarySize,Space.components]; omega
    have m := Nat.mul_le_mul cap.1 (show 8*g.own.length+6≤8*s+6 by omega)
    change (pruneT g.opposite g.own).ticks+4*g.heaps.length+5≤s*(8*s+10)+6
    rw [show 8*s+10=8*s+6+4 by omega,Nat.mul_add]; omega

/-- The composition statement lets a relative or textbook PSPACE library
supply its own reduction to quantified 3-CNF. -/
def substPoly (p x : BoundPoly) : BoundPoly := match p with
  | .constant c => .constant c | .input => x
  | .plus a b => substPoly a x + substPoly b x
  | .times a b => substPoly a x * substPoly b x

theorem subst_eval (p x : BoundPoly) (s : Nat) : (substPoly p x).eval s=p.eval (x.eval s) := by
  induction p <;> simp_all [substPoly,BoundPoly.eval] <;> rfl

structure Three where
  formula : SparseQ
  ne : formula.flags≠[]
  short : ∀ c∈formula.clauses,c.length≤3

def compose (r : α→Work Three) (a : α) : Work Drawing :=
  let q := r a
  let out := sparseProgram q.value.formula q.value.ne q.value.short
  ⟨out.value,q.ticks+out.ticks+1⟩

theorem compose_reductions (size : α→Nat) (problem : α→Prop) (r : α→Work Three) (time length : BoundPoly)
    (correct : ∀ a,problem a ↔ (r a).value.formula.True)
    (timeBound : ∀ a,(r a).ticks≤time.eval (size a))
    (lengthBound : ∀ a,sparseBits (r a).value.formula≤length.eval (size a)) (a : α) :
    (problem a ↔ belongs (compose r a).value.position .N) ∧
    (compose r a).ticks≤(time+substPoly sparsePoly length+1).eval (size a) := by
  let q := (r a).value
  have h := sparse_reduction q.formula q.ne q.short
  constructor
  · exact (correct a).trans (outcome_classes q.formula q.ne q.short).1.symm
  · have cap := poly_mono sparsePoly (lengthBound a)
    have t := timeBound a
    change (r a).ticks+(sparseProgram q.formula q.ne q.short).ticks+1≤
      time.eval (size a)+(substPoly sparsePoly length).eval (size a)+1
    rw [subst_eval]
    exact Nat.add_le_add_right (Nat.add_le_add t (Nat.le_trans h.2.2 cap)) 1

end UnaryGarden.Classes
