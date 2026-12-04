import Hackengarden

/-! Unary encodings charge one unit per edge and one delimiter per component.
The explicit stack of positions on a depth-first branch has quadratic size. -/
namespace UnaryGarden.Space
open NormalGarden SuitedGame

def edges (s : Position) :=
  s.opposite.sum+s.own.sum+s.heaps.sum+2*(s.opposite.length+s.own.length)

def components (s : Position) := s.opposite.length+s.own.length+s.heaps.length

def unarySize (s : Position) := 1+edges s+components s

theorem move_size (m : Move s t) : edges t<edges s ∧ components t=components s := by
  cases m with
  | bare p _ => have a := pick_sum p; have b := p.length; simp [edges,components] at *; omega
  | owned p _ => have a := pick_sum p; have b := p.length; simp [edges,components] at *; omega
  | opponent p _ => have a := pick_sum p; have b := p.length; simp [edges,components] at *; omega

/-- A depth-first path lists its child positions after the root. -/
inductive Descends : Position → List Position → Prop
  | stop {s} : Descends s []
  | step {s t ts} : Move s t → Descends t ts → Descends s (t::ts)

theorem branch_bound (path : Descends s ts) :
    ts.length ≤ edges s ∧ (ts.map unarySize).sum ≤ ts.length*unarySize s := by
  induction path with
  | stop => simp
  | @step s t ts mov _ ih =>
    have drop := move_size mov
    have le : unarySize t ≤ unarySize s := by unfold unarySize; omega
    have h := Nat.mul_le_mul_left ts.length le
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- Total unary size of all positions on one recursion stack, including its root. -/
theorem quadratic_stack (path : Descends s ts) :
    unarySize s+(ts.map unarySize).sum ≤ (unarySize s)^2 := by
  have bound := branch_bound path
  have len : ts.length+1 ≤ unarySize s := by unfold unarySize; omega
  have product := Nat.mul_le_mul_right (unarySize s) len
  rw [Nat.succ_mul] at product
  rw [Nat.pow_two]
  omega

end UnaryGarden.Space
