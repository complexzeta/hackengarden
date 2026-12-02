import HackengardenCore
import DescriptiveComplexity.Problems.Qsat.Hardness
import Mathlib.Data.Fintype.Sort

namespace Hackengarden.QsatBridge
open FirstOrder DescriptiveComplexity FirstOrder.Language FirstOrder.Language.Structure
open GardenFormula NormalGarden

variable {A : Type} [Language.qsat.Structure A]

def Clause (c : A) : Prop := RelMap qsIsClause ![c]
def Pos (c v : A) : Prop := RelMap qsPosIn ![c,v]
def Neg (c v : A) : Prop := RelMap qsNegIn ![c,v]
def Live (c : A) := Clause c ∧ ¬ ∃ v, IsQVar v ∧ Pos c v ∧ Neg c v

structure Layout (A : Type) [Language.qsat.Structure A] where
  n : Nat
  c : Nat
  vs : Fin n ≃ {x : A // IsQVar x}
  cs : Fin c ≃ {x : A // Live x}
  order : ∀ i j, QPrec (A:=A) (vs i).val (vs j).val ↔ j < i

noncomputable def layout [Fintype A] (wf : QsatWf A) : Layout A := by
  classical
  let V := {x : A // IsQVar x}
  let R (x y : V) := QPrec y.val x.val
  letI : IsStrictTotalOrder V R := {
    irrefl := fun x => wf.irrefl x.val
    trans := fun _ _ _ h g => wf.trans _ _ _ g h
    trichotomous := fun x y a b => by
      apply Subtype.ext
      by_contra ne
      exact (wf.total _ _ x.property y.property ne).elim b a
  }
  letI : LinearOrder V := linearOrderOfSTO R
  let e := monoEquivOfFin V rfl
  exact ⟨_,_,e.toEquiv,(Fintype.equivFin _).symm,fun i j => e.lt_iff_lt⟩

noncomputable def toInput (P : Layout A) : Instance := by
  classical
  exact {
    n := P.n
    c := P.c
    univ := fun i => if h : i<P.n then decide (IsQAll (P.vs ⟨i,h⟩).val) else false
    literal := fun c i => if hc : c<P.c then if hi : i<P.n then
      let x := (P.vs ⟨i,hi⟩).val
      let y := (P.cs ⟨c,hc⟩).val
      if Pos y x then some true else if Neg y x then some false else none
      else none else none
  }

private theorem match_literal (P : Layout A) (c : Fin P.c) (i : Fin P.n) (b : Bool) :
    (toInput P).literal c.val i.val=some b ↔
      (Pos (P.cs c).val (P.vs i).val ∧ b=true) ∨ (Neg (P.cs c).val (P.vs i).val ∧ b=false) := by
  classical
  have clean := (P.cs c).property.2
  have h : ¬(Pos (P.cs c).val (P.vs i).val ∧ Neg (P.cs c).val (P.vs i).val) :=
    fun lit => clean ⟨_,(P.vs i).property,lit⟩
  by_cases pos : Pos (P.cs c).val (P.vs i).val <;>
    by_cases neg : Neg (P.cs c).val (P.vs i).val <;>
    cases b <;> simp_all [toInput]

private theorem matrix_bridge (P : Layout A) (v : Nat → Bool) (τ : A→Prop)
    (val : ∀ i : Fin P.n, τ (P.vs i).val ↔ v i=true) :
    QsatMatrix τ ↔ matrix (toInput P) v := by
  constructor
  · intro m c hc
    let c' : Fin P.c := ⟨c,hc⟩
    obtain ⟨x,hv,lit⟩ := m (P.cs c').val (P.cs c').property.1
    let i := P.vs.symm ⟨x,hv⟩
    have eq : P.vs i=⟨x,hv⟩ := P.vs.apply_symm_apply _
    refine ⟨i,i.isLt,(match_literal P c' i _).2 ?_⟩
    have v' := val i
    rw [eq] at v' ⊢
    rcases lit with ⟨hp,ht⟩|⟨hn,hf⟩
    · exact Or.inl ⟨hp,v'.1 ht⟩
    · exact Or.inr ⟨hn,by cases h : v i <;> simp_all⟩
  · intro m c hc
    classical
    by_cases taut : ∃ x, IsQVar x ∧ Pos c x ∧ Neg c x
    · obtain ⟨x,hx,hp,hn⟩ := taut
      exact ⟨x,hx,by by_cases h : τ x; exact Or.inl ⟨hp,h⟩; exact Or.inr ⟨hn,h⟩⟩
    · let c' := P.cs.symm ⟨c,hc,taut⟩
      have ce : P.cs c'=⟨c,hc,taut⟩ := P.cs.apply_symm_apply _
      obtain ⟨i,hi,lit⟩ := m c' c'.isLt
      let i' : Fin P.n := ⟨i,hi⟩
      have h := (match_literal P c' i' (v i)).1 lit
      rw [ce] at h
      refine ⟨(P.vs i').val,(P.vs i').property,?_⟩
      rcases h with ⟨hp,hb⟩|⟨hn,hb⟩
      · exact Or.inl ⟨hp,(val i').2 hb⟩
      · exact Or.inr ⟨hn,fun h => by have h' := (val i').1 h; change v i=true at h'; simp_all⟩

theorem eval_bridge (P : Layout A) (wf : QsatWf A) (k : Nat) (hk : k≤P.n)
    (D τ : A→Prop) (v : Nat→Bool) (played : ∀ i : Fin P.n, D (P.vs i).val ↔ k ≤ i.val)
    (val : ∀ i : Fin P.n, τ (P.vs i).val ↔ v i=true) :
    QsatWins D τ ↔ eval (toInput P) k v := by
  classical
  induction k generalizing D τ v with
  | zero =>
    rw [qsatWins_leaf_iff]
    · exact matrix_bridge P v τ val
    · intro x hx
      let i := P.vs.symm ⟨x,hx⟩
      have h := (played i).2 (Nat.zero_le _)
      simpa [i] using h
  | succ k ih =>
    let i : Fin P.n := ⟨k,by omega⟩
    let x := (P.vs i).val
    have least : QLeast D x := by
      refine ⟨(P.vs i).property,fun d => by have h := (played i).1 d; change k+1≤k at h; omega,?_⟩
      intro y hy ny prec
      let j := P.vs.symm ⟨y,hy⟩
      have eq : P.vs j=⟨y,hy⟩ := P.vs.apply_symm_apply _
      have pj : i<j := (P.order j i).1 (by simpa [eq,x] using prec)
      have dj := (played j).2 (by change k+1≤j.val; exact pj)
      rw [eq] at dj; exact ny dj
    have branch (b : Bool) : QsatWins (qAdd D x) (qUpd τ x b) ↔ eval (toInput P) k (put v k b) := by
      apply ih (by omega)
      · intro j
        by_cases e : j=i
        · subst j; simp [x,i]
        · have ne : (P.vs j).val≠x := fun eq => e (P.vs.injective (Subtype.ext eq))
          have idx : j.val≠k := fun eq => e (Fin.ext eq)
          simp [qAdd,ne,played] <;> omega
      · intro j
        by_cases e : j=i
        · subst j; simp [x,i,put]
        · have ne : (P.vs j).val≠x := fun eq => e (P.vs.injective (Subtype.ext eq))
          have idx : j.val≠k := fun eq => e (Fin.ext eq)
          rw [qUpd_ne _ _ ne,val j,put,if_neg idx]
    by_cases all : IsQAll x
    · rw [qsatWins_all_iff wf least all,eval]
      have q : (toInput P).univ k=true := by simpa [toInput,i,x,show k<P.n by omega] using all
      rw [q]; simp only [ite_true]; exact forall_congr' branch
    · rw [qsatWins_ex_iff wf least all,eval]
      have q : (toInput P).univ k=false := by simpa [toInput,i,x,show k<P.n by omega] using all
      rw [q]; simp only [Bool.false_eq_true,ite_false]; exact exists_congr branch

/-- Translation of every finite relational QSAT instance to normal-play flowers.
    A malformed order is sent to the empty, losing garden. Tautologies are removed. -/
noncomputable def fromRelations (A : Type) [Language.qsat.Structure A] [Fintype A] : Position := by
  classical
  exact if wf : QsatWf A then garden (toInput (layout wf)) else ⟨[],[],[]⟩

theorem relations_correct (A : Type) [Language.qsat.Structure A] [Fintype A] :
    QSAT.Holds A ↔ Win (fromRelations A) := by
  classical
  change QsatWf A ∧ QsatWins _ _ ↔ _
  by_cases wf : QsatWf A
  · simp only [fromRelations,dif_pos wf,wf,true_and]
    apply Iff.trans _ (qbf_iff_normal_play _)
    let P := layout wf
    exact eval_bridge P wf P.n (Nat.le_refl _) _ _ _ (by intro i; simp [i.isLt]) (by simp)
  · simp [fromRelations,wf,bare_wins,nim]

/-- The first stage is a fixed finite-dimensional first-order interpretation for
    each PSPACE problem. Its garden has precisely the outcome of the source instance. -/
theorem pspace_source_reduction {L : FirstOrder.Language} [L.IsRelational]
    (P : DecisionProblem L) (hP : PSPACE.Mem P) :
    ∃ R : RelOrderedFOReduction P QSAT,
      ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
        letI : Finite R.Tag := R.tagFinite
        letI := R.toRelInterpretation.mapRel_finite A
        letI := Fintype.ofFinite (R.toRelInterpretation.MapRel A)
        P A ↔ Win (fromRelations (R.toRelInterpretation.MapRel A)) := by
  classical
  have hard : ∀ {L' : FirstOrder.Language} [L'.IsRelational] (Q : DecisionProblem L'),
      SOTCDefinable Q → Nonempty (RelOrderedFOReduction Q QSAT) :=
    (cofinalHard_iff _ QSAT).1 QSAT_PSPACE_complete.2
  obtain ⟨R⟩ := hard P hP
  refine ⟨R,fun A _ _ _ _ => ?_⟩
  letI := R.tagFinite
  letI := R.toRelInterpretation.mapRel_finite A
  letI := Fintype.ofFinite (R.toRelInterpretation.MapRel A)
  exact (R.correct A).trans (relations_correct _)

#print axioms pspace_source_reduction
#print axioms relations_correct
#print axioms DescriptiveComplexity.QSAT_PSPACE_complete

end Hackengarden.QsatBridge
