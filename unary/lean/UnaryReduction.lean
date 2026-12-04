import UnaryProgram

namespace UnaryGarden.Cost
open Compiler Cover Words Hackengarden

/-- Two color-indexed lists. Each element contains exactly one token per green
edge. Its list delimiter represents the top edge of the specified color. -/
structure Drawing where
  red : List (List Unit)
  blue : List (List Unit)

def Drawing.position (d : Drawing) : NormalGarden.Position :=
  ⟨d.red.map (fun stem => stem.length-1),d.blue.map (fun stem => stem.length-1),[]⟩

def unaryHand (xs : List Nat) :=
  visitMap (fun p => (⟨List.replicate (p+1) (),4*(p+1)+2⟩ : Work (List Unit))) xs

def write (p : NormalGarden.Position) : Work Drawing :=
  let a := unaryHand p.opposite; let b := unaryHand p.own
  ⟨⟨a.value,b.value⟩,a.ticks+b.ticks+2⟩

theorem write_time (f : Compiler.Input) :
    ((write (Compiler.garden f)).value).position=Compiler.garden f ∧
      (write (Compiler.garden f)).ticks≤2*(1+(lim f+1)*(4*heightPoly.eval (scale f)+5))+2 := by
  let g := Compiler.garden f
  let H := heightPoly.eval (scale f)
  have one (xs : List Nat) (hs : ∀ x∈xs,x+1≤H) :=
    visit_map xs (fun p => (⟨List.replicate (p+1) (),4*(p+1)+2⟩ : Work (List Unit))) (c:=4*H+2)
      (by intro x hx; have := hs x hx; dsimp; omega)
  have a := one g.opposite (fun _ h => unary_height f (.inl h))
  have b := one g.own (fun _ h => unary_height f (.inr h))
  have la : g.opposite.length=(cards f).length+1 := by simp [g,Compiler.garden,Cert.draw,Physical.garden,BareWrapper.liftHand,Physical.redBase,hand]
  have lb : g.own.length=(cards f).length+1 := by simp [g,Compiler.garden,Cert.draw,Physical.garden,BareWrapper.liftHand,Physical.blueBase,hand]
  constructor
  · change NormalGarden.Position.mk (((unaryHand g.opposite).value).map _) (((unaryHand g.own).value).map _) []=g
    simp only [unaryHand,a.1,b.1,List.map_map,Function.comp_def,List.length_replicate,Nat.add_one_sub_one,List.map_id_fun]
    change NormalGarden.Position.mk (g.opposite.map id) (g.own.map id) []=g
    rw [List.map_id,List.map_id]
    rfl
  · have cards := (room_bounds f).2.2.2.2.1
    have ub := Nat.mul_le_mul_right (4*H+5) (Nat.add_le_add_right cards 1)
    have ca := a.2; have cb := b.2
    change (unaryHand g.opposite).ticks≤1+g.opposite.length*(4*H+5) at ca
    change (unaryHand g.own).ticks≤1+g.own.length*(4*H+5) at cb
    rw [la] at ca; rw [lb] at cb
    change (unaryHand g.opposite).ticks+(unaryHand g.own).ticks+2≤2*(1+(lim f+1)*(4*H+5))+2
    omega

/-- Requests, greedy family, cached scalar dimensions, both hands, and the
explicit unary writer, in execution order. -/
def program (f : Compiler.Input) : Work Drawing :=
  let v := f.flags.length
  let cs := List.replicate v none :: f.cs
  let q := requestsT v cs
  let r := rowsT v (16*(q.value.length.log2+1)) q.value
  let p := drawT f (frame f r.value)
  let g := write p.value
  ⟨g.value,q.ticks+r.ticks+p.ticks+g.ticks+16*(1+v+f.cs.length+q.value.length)⟩

/-- A polynomial over the nonnegative integers. Its argument is the number of
flags plus the number of clauses plus one. -/
def timePoly : GardenQBF.BoundPoly :=
  let s := GardenQBF.BoundPoly.input
  let N := 256*((s+1)*(s+1))
  let rq := 2*(1+N*(8*N+8))+8*N+8
  let choose := 2*(1+N*(6*N+5))+6*N+10
  let row := 1+N*choose+(1+N*(6*N+6))+4
  let wd := 4+N*(N+8)
  let query := (N+1)+N*(4*N+12)+(1+N*(wd+3))+10*N+32
  let unit := query+wd+10*N+16
  let render := 2*(1+N*(128*unit+3))+128*unit+32*(N+1)*(N+N+1)+256*(N+N+N+1)
  let unary := 2*(1+(N+1)*(4*heightPoly+5))+2
  (1+N*rq+4*N+2)+(1+N*row)+render+unary+16*(1+N+N+N)

theorem program_correct (f : Compiler.Input) :
    (program f).value.position=Compiler.garden f ∧ (program f).ticks≤timePoly.eval (scale f) := by
  let N := lim f
  let v := n f
  let cs := matrix f
  let q := requestsT v cs
  let k := 16*(q.value.length.log2+1)
  let r := rowsT v k q.value
  have ⟨nv,nc,nq,nr,_,_,_⟩ := room_bounds f
  have qSpec := requests_time v cs nc (fun c hc => Nat.le_trans (Nat.le_of_eq (matrix_shape f c hc)) nv)
  have qv : q.value=requests v cs := qSpec.1
  have qm : q.value.length≤N := by rw [qv]; exact nq
  have rSpec := rows_time v k nv q.value qm
  have rv : r.value=Compiler.rows f := by rw [show r.value=Cover.rows v k q.value from rSpec.1]; simp [k,qv,Compiler.rows,family,v,cs]
  have kl : k≤N := by
    have len := (row_lengths v k q.value).1
    rw [←rSpec.1] at len
    change r.value.length=k at len
    rw [←len,rv]; exact nr
  have eq : (drawT f (frame f r.value)).value=Compiler.garden f := by rw [rv]; exact (draw_time f).1
  constructor
  · change (write (drawT f (frame f r.value)).value).value.position=_
    rw [eq]; exact (write_time f).1
  · change q.ticks+r.ticks+(drawT f (frame f r.value)).ticks+(write (drawT f (frame f r.value)).value).ticks+
        16*(1+v+f.cs.length+q.value.length)≤_
    rw [eq,rv]
    have qtime : q.ticks≤1+v*requestStep N+4*v+2 := qSpec.2
    have rtime : r.ticks≤1+k*rowStep N := rSpec.2
    have drawB := (draw_time f).2; have writeB := (write_time f).2
    have rq := Nat.mul_le_mul_right (requestStep N) (show v≤N from nv)
    have rr := Nat.mul_le_mul_right (rowStep N) kl
    have cc : f.cs.length≤N := (view_fit f).clauses
    change _≤(1+N*requestStep N+4*N+2)+(1+N*rowStep N)+drawBudget N+
      (2*(1+(N+1)*(4*heightPoly.eval (scale f)+5))+2)+16*(1+N+N+N)
    change (drawT f (frame f (Compiler.rows f))).ticks≤drawBudget N at drawB
    change (write (Compiler.garden f)).ticks≤2*(1+(N+1)*(4*heightPoly.eval (scale f)+5))+2 at writeB
    have vv : v≤N := nv
    omega

/-- The actual, costed, unary-output reduction with both outcome bits. -/
theorem unary_outcome_reduction (f : Compiler.Input) :
    (NormalGarden.Win (program f).value.position ↔ Protocol.trueMatrix f.flags 0 f.cs) ∧
    NormalGarden.Win (GardenQBF.flip (program f).value.position) ∧
    (program f).ticks≤timePoly.eval (scale f) ∧
    Space.unarySize (program f).value.position≤sizePoly.eval (scale f) := by
  rw [(program_correct f).1]
  exact ⟨(outcome_equivalence f).1,(outcome_equivalence f).2,(program_correct f).2,unary_size f⟩

end UnaryGarden.Cost
