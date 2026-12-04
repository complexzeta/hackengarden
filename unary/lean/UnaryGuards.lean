import UnaryRounds
import UnaryWords

/-! The stage numbers and masks used to restrict the timing of clause and
variable moves. The variable code uses one bit in each consecutive pair. -/
namespace UnaryGarden.Guards
open XorBounds

theorem complement_disjoint {w s a : Nat} (hs : s<2^w) :
    s &&& (top w ^^^ a)=0 ↔ s &&& a=s := by
  rw [Nat.and_xor_distrib_left,top,Nat.and_two_pow_sub_one_of_lt_two_pow hs]
  constructor
  · intro h
    have k := congrArg (fun z => s ^^^ z) h
    simpa [←Nat.xor_assoc] using k
  · intro h; simp [h]

def idWord : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, i => 4*idWord w (i/2)+(1+i%2)

theorem width (w i : Nat) : idWord w i < 2^(2*w) := by
  induction w generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    have h := ih (i/2)
    rw [Nat.mul_succ,Nat.pow_add]; simp only [idWord,Nat.reducePow]; omega

theorem incomparable {w i j : Nat} (hi : i<2^w) (hj : j<2^w) (sub : idWord w i &&& idWord w j=idWord w i) : i=j := by
  induction w generalizing i j with
  | zero => simp at hi hj; omega
  | succ w ih =>
    have h k : idWord (w+1) k/2^2=idWord w (k/2) := by simp [idWord]; omega
    have lo k : idWord (w+1) k%2^2=1+k%2 := by simp [idWord]; omega
    have high := congrArg (· /2^2) sub
    have low := congrArg (· %2^2) sub
    simp only [Nat.and_div_two_pow,h] at high
    simp only [Nat.and_mod_two_pow,lo] at low
    rw [Nat.pow_succ] at hi hj
    have eq := ih (i:=i/2) (j:=j/2) (by omega) (by omega) high
    have a : i%2=0 ∨ i%2=1 := by omega
    have b : j%2=0 ∨ j%2=1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b] at low <;> omega

theorem and_block {d x y a b : Nat} (ha : a<2^d) (hb : b<2^d) :
    block d x a &&& block d y b = block d (x &&& y) (a &&& b) := by
  rw [← split_block d (block d x a &&& block d y b)]
  simp only [Nat.and_div_two_pow,Nat.and_mod_two_pow,block_div _ _ _ ha,block_div _ _ _ hb,
    block_mod _ _ _ ha,block_mod _ _ _ hb]

def stage (w rank i : Nat) (read : Bool) :=
  block 3 (block (2*w) rank (idWord w i)) (if read then 5 else 3)
def variableMask (w i : Nat) := block 3 (top (2*w) ^^^ idWord w i) 4

private theorem id_and {w i j rank : Nat} :
    block (2*w) rank (idWord w i) &&& (top (2*w) ^^^ idWord w j) =
      idWord w i &&& (top (2*w) ^^^ idWord w j) := by
  have fit : top (2*w) < 2^(2*w) := by unfold top; have := Nat.two_pow_pos (2*w); omega
  have h := and_block (x:=rank) (y:=0) (width w i) (Nat.xor_lt_two_pow fit (width w j))
  simpa [block] using h

theorem fits_variable {w i j rank : Nat} {read : Bool} (hi : i<2^w) (hj : j<2^w) :
    stage w rank i read &&& variableMask w j = 0 ↔ i=j ∧ read=false := by
  have hr : (if read then 5 else 3) < 2^3 := by cases read <;> decide
  rw [stage,variableMask,and_block hr (by decide),id_and]
  have c := complement_disjoint (a:=idWord w j) (width w i)
  have iff : idWord w i &&& (top (2*w) ^^^ idWord w j)=0 ↔ i=j := by
    rw [c]; exact ⟨incomparable hi hj,fun eq => by simp [eq]⟩
  cases read <;> simp [block,iff]
  omega

theorem fits_clause (w rank i : Nat) (read : Bool) : stage w rank i read &&& 2=0 ↔ read=true := by
  have hr : (if read then 5 else 3) < 2^3 := by cases read <;> decide
  have hh := and_block (x:=block (2*w) rank (idWord w i)) (y:=0) hr (show 2<2^3 by decide)
  cases read <;> simp [stage,block] at hh ⊢ <;> omega

theorem fixes {a s : Nat} : round a a s = s ↔ s &&& a=0 := by
  constructor
  · intro h; rw [←h]; exact lower_disjoint _ _
  · exact disjoint_fixed _ _

/-- A clause card preserves an individual literal at the reference precisely
when the literal occurs in that clause. -/
theorem clause_membership {n : Nat} {cs : List Cover.Request}
    (narrow : ∀ c∈cs,Cover.fixed c≤3) (size : ∀ c∈cs,c.length=n)
    {l : Words.Lit} (hl : l.1<n) {c : Cover.Request} (hc : c∈cs) :
    let rs := Cover.family n (Words.requests n cs)
    let s := Words.word rs l
    let a := top (rs.length+2) ^^^ Words.allowed n rs c
    round (4*a) (4*a+1) (4*s+2) = 4*s+2 ↔ Words.InClause c l := by
  dsimp only
  exact (clause_test _ _).trans ((complement_disjoint (Words.word_size _ _)).trans
    (Words.membership narrow size hl hc))

end UnaryGarden.Guards
