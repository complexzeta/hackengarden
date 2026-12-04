import UnaryWords

/-! The reference and its predecessor for variable moves. A visible literal is
the word left in the data field between its administrative moves. -/
namespace UnaryGarden.Variable
open XorBounds Words Cover

/-- The two possible timings of an existential variable's only card. -/
theorem existential_update {p n r : Nat} (dis : p &&& n=0) (small : r<4) :
    round (4*n) (4*p) (4*p+r)=4*n+r := by
  have share : (p ^^^ n) &&& p=p := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun z : Nat => z.testBit i) dis
    simp only [Nat.testBit_and,Nat.zero_testBit] at h
    cases e : p.testBit i <;> cases g : n.testBit i <;> simp_all
  have eq := data_round small dis share
  rw [Nat.xor_comm p n] at eq
  simpa [Nat.xor_assoc] using eq

/- The mask calculations use extensional equality on individual binary digits. -/
private theorem three_bits {a b e : Nat} (ab : a &&& b=0) (ae : a &&& e=0)
    (be : b &&& e=0) :
    ((a|||b) &&& e=0) ∧ (((a|||b) ^^^ e) &&& a=a) ∧
    ((((a|||b) ^^^ e) ^^^ a)=b|||e) ∧ ((a|||b) &&& a=a) ∧
    (((a|||b) ^^^ a)=b) ∧ ((b ^^^ e) &&& b=b) ∧ (((b ^^^ e) ^^^ b)=e) ∧
    ((b|||e) &&& b=b) ∧ (((b|||e) ^^^ b)=e) := by
  repeat' apply And.intro
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    have h₁ := congrArg (fun z : Nat => z.testBit i) ab
    have h₂ := congrArg (fun z : Nat => z.testBit i) ae
    have h₃ := congrArg (fun z : Nat => z.testBit i) be
    simp only [Nat.testBit_and,Nat.zero_testBit] at h₁ h₂ h₃
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases he : e.testBit i <;> simp_all

/-- Let a be the first word removed by Right and b the survivor. In either
order of Left's cards the exit is e. With the zero card first, the read is b.
With the marker first, the read is b union e. -/
theorem universal_updates {a b e r : Nat} (ab : a &&& b=0) (ae : a &&& e=0)
    (be : b &&& e=0) (small : r<4) :
    round 0 (4*a) (4*(a|||b)+r) = 4*b+r ∧
    round (4*e) (4*b) (4*b+r) = 4*e+r ∧
    round (4*e) (4*a) (4*(a|||b)+r) = 4*(b|||e)+r ∧
    round 0 (4*b) (4*(b|||e)+r) = 4*e+r := by
  obtain ⟨allE,plusA,mark,allA,surv,beB,ends,beB',ends'⟩ := three_bits ab ae be
  have a₁ := data_round (s:=a|||b) (p:=0) (q:=a) small (by simp) (by simpa using allA)
  have a₂ := data_round small be beB
  have a₃ := data_round small allE plusA
  have a₄ := data_round (s:=b|||e) (p:=0) (q:=b) small (by simp) (by simpa using beB')
  simp only [Nat.mul_zero,Nat.xor_zero,surv,ends,mark,ends'] at a₁ a₂ a₃ a₄
  exact ⟨a₁,a₂,a₃,a₄⟩

/-- Between variables the complementary bounds transfer every reserve digit. -/
theorem transfer {d f u r : Nat} (hf : f≤top d) (hu : u≤top d) (hr : r<4) :
    round (4*(top d-f)) (4*(top d-u)) (4*f+r)=4*u+r := by
  have bound : top d < 2^d := by unfold top; have := Nat.two_pow_pos d; omega
  have cf := VariableGates.full_xor d f (by omega)
  have cu := VariableGates.full_xor d u (by omega)
  change top d ^^^ f = top d-f at cf
  change top d ^^^ u = top d-u at cu
  have fill : f ^^^ (top d-f) = top d := by rw [←cf,Nat.xor_comm (top d) f,←Nat.xor_assoc]; simp
  have clear : top d ^^^ (top d-u) = u := by rw [←cu,←Nat.xor_assoc]; simp
  have dis : f &&& (top d-f)=0 := by
    have h := xor_add_identity f (top d-f); rw [fill] at h; omega
  have sub : top d &&& (top d-u) = top d-u := by
    have h := xor_add_identity (top d) (top d-u); rw [clear] at h; omega
  have h := data_round (q:=top d-u) hr dis (by simpa [fill] using sub)
  simpa only [fill,clear] using h

private theorem subset_bits (a b : Nat) : a &&& b=a ↔ ∀ i,a.testBit i=true → b.testBit i=true := by
  constructor
  · intro h i hi; have eq := congrArg (fun z : Nat => z.testBit i) h; simpa [hi] using eq
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    cases e : a.testBit i <;> simp_all

/-- Before either universal card is used, both signs are present. No normalized
clause can contain this read configuration. -/
theorem both_signs_fail {n i : Nat} {cs : List Request}
    (narrow : ∀ c∈cs,fixed c≤3) (size : ∀ c∈cs,c.length=n) (hi : i<n)
    {c : Request} (hc : c∈cs) :
    let rs := family n (requests n cs)
    let u := word rs (i,true) ||| word rs (i,false)
    u &&& allowed n rs c ≠ u := by
  let rs := family n (requests n cs)
  dsimp only
  intro eq
  have all := (subset_bits _ _).1 eq
  have sub (b : Bool) : word rs (i,b) &&& allowed n rs c = word rs (i,b) := by
    apply (subset_bits _ _).2; intro j bit
    apply all j
    change (word rs (i,true) ||| word rs (i,false)).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases b with
    | false => exact Or.inr bit
    | true => exact Or.inl bit
  have p := (membership narrow size (l:=(i,true)) hi hc).1 (sub true)
  have q := (membership narrow size (l:=(i,false)) hi hc).1 (sub false)
  simp_all [InClause]

/-- Any read containing the marker fails every clause, regardless of its other bits. -/
theorem marker_fails (n s : Nat) (rs : List Row) (c : Request) (mark : s%2=1) :
    s &&& allowed n rs c ≠ s := by
  intro sub
  have hh := (subset_bits _ _).1 sub 0 (by simp [Nat.testBit_zero,mark])
  have mem : ∃ v∈(clauseLits n c).map (word rs),v.testBit 0=true := by
    exact (Words.union_bit _ _).1 hh
  obtain ⟨v,hv,bit⟩ := mem
  obtain ⟨l,_,rfl⟩ := List.mem_map.1 hv
  simp [Nat.testBit_zero,even_word] at bit

end UnaryGarden.Variable
