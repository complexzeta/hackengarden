import Hackengarden

/-! Numerical lemmas for the polynomial-stage clock and the literal tests.
A bound is the largest remnant allowed by a green cut. -/
namespace UnaryGarden
open XorBounds

def round (p q x : Nat) := lower q (upper p x)
def top (w : Nat) := 2^w - 1

theorem round_mono (p q : Nat) {x y : Nat} (h : x ≤ y) : round p q x ≤ round p q y :=
  lower_mono _ _ _ (upper_mono _ _ _ h)

theorem xor_one {x : Nat} : x ^^^ 1 = if x % 2 = 1 then x-1 else x+1 := by
  have hd : (x ^^^ 1)/2 = x/2 := by simp [Nat.xor_div_two]
  have hm := Nat.xor_mod_two_eq_one (a := x) (b := 1)
  split <;> omega

/-- A strict inequality between the bounds loses at least one point on odd input. -/
theorem strict_on_odd {p q x : Nat} (hb : p < q) (hx : x%2=1) : round p q x < x := by
  obtain ⟨r,hr,he⟩ := upper_attained p x
  have hr' : r ^^^ 1 ≤ q := by rw [xor_one]; split <;> omega
  have h := lower_le (upper p x) q (r ^^^ 1) hr'
  rw [he, Nat.xor_assoc, ← Nat.xor_assoc r r, Nat.xor_self, Nat.zero_xor,
    xor_one, if_pos hx] at h
  unfold round
  rw [he]
  omega

theorem kills_small {p q x : Nat} (hb : p < q) (hx : x ≤ 1) : round p q x = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · exact (lower_eq_zero_iff _ _).2 (by rw [upper_zero]; omega)
  · have hs := strict_on_odd hb (x := x) (by omega)
    omega

theorem upper_full_iff {w p x : Nat} (hp : p < 2^w) (hx : x < 2^w) :
    upper p x = top w ↔ top w - x ≤ p := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := upper_attained p x
    have hi := congrArg (fun a => a ^^^ x) (he.symm.trans h)
    have hcancel : (x ^^^ r) ^^^ x = r := by rw [Nat.xor_comm x r]; simp [Nat.xor_assoc]
    simp only at hi
    rw [hcancel, top, VariableGates.full_xor w x hx] at hi
    unfold top
    omega
  · exact VariableGates.full_upper w p x hp hx

theorem lower_full {w q : Nat} (hq : q < 2^w) : lower q (top w) = top w-q := by
  obtain ⟨r,hr,he⟩ := lower_attained q (top w)
  have h := lower_le (top w) q q (Nat.le_refl _)
  simp only [top, VariableGates.full_xor w q hq, VariableGates.full_xor w r (by omega)] at *
  omega

def gate (w s t : Nat) := round (top w-s) (top w-t)

theorem gate_cap {w s t x : Nat} (ht : t ≤ top w) (hx : x ≤ top w) :
    gate w s t x ≤ t := by
  have hp := Nat.two_pow_pos w
  have hu : upper (top w-s) x ≤ top w := by
    unfold top at *; have h := upper_fits w (2^w-1-s) x (by omega) (by omega); omega
  have hq : top w-t < 2^w := by unfold top; omega
  have h := lower_mono (top w-t) _ _ hu
  rw [lower_full hq] at h
  unfold gate round
  omega

theorem gate_exact {w s t x : Nat} (hs : s ≤ x) (hx : x ≤ top w) (ht : t ≤ top w) :
    gate w s t x = t := by
  have h := Nat.two_pow_pos w
  have bound : top w < 2^w := by unfold top; omega
  unfold gate round
  rw [(upper_full_iff (w:=w) (p:=top w-s) (x:=x) (by omega) (by omega)).2 (by omega), lower_full (w:=w) (by omega)]
  omega

/-- Below the intended entry score, a gate with odd target misses that target. -/
theorem gate_deficit {w s t x : Nat} (hs : s ≤ top w) (ht : t ≤ top w)
    (odd : t%2=1) (early : x < s) : gate w s t x < t := by
  have bound : top w < 2^w := by unfold top; have := Nat.two_pow_pos w; omega
  have fullOdd : top w % 2 = 1 := by
    cases w with
    | zero => simp [top] at ht; omega
    | succ w => simp only [top, Nat.pow_succ]; have := Nat.two_pow_pos w; omega
  let p := top w-s
  let q := top w-t
  have hp : p < 2^w := by dsimp [p]; omega
  have hq : q+1 < 2^w := by dsimp [q]; omega
  have hu := upper_fits w p x hp (by omega)
  have ne : upper p x ≠ top w := fun h => by
    have h' := (upper_full_iff hp (by omega)).1 h; dsimp [p] at h'; omega
  have hle : upper p x ≤ top w-1 := by unfold top at *; omega
  have a := lower_mono q _ _ hle
  have b := lower_le (top w-1) q q (Nat.le_refl _)
  have flip₁ : top w ^^^ 1 = top w - 1 := by rw [xor_one, if_pos fullOdd]
  have flip₂ : 1 ^^^ q = q+1 := by
    rw [Nat.xor_comm, xor_one, if_neg]; dsimp [q]; omega
  have ee : (top w-1) ^^^ q = top w - (q+1) := by
    rw [← flip₁, Nat.xor_assoc, flip₂, top, VariableGates.full_xor _ _ hq]
  rw [ee] at b
  change lower q (upper p x) < t
  dsimp [q,top] at *
  omega

/-- A final gate with reply bound one below the all-ones word is an exact Boolean test. -/
theorem terminal_gate {w s x : Nat} (hw : 0 < w) (hs : s ≤ top w) (hx : x ≤ top w) :
    round (top w-s) (top w-1) x = if s ≤ x then 1 else 0 := by
  have pos : 1 ≤ top w := by
    cases w with
    | zero => omega
    | succ w => simp only [top,Nat.pow_succ]; have := Nat.two_pow_pos w; omega
  split
  next h => exact gate_exact h hx pos
  next h => have g := gate_deficit hs pos (by decide : 1%2=1) (Nat.lt_of_not_ge h)
            change gate w s 1 x = 0; omega

theorem round_project (d p q x : Nat) :
    round p q x / 2^d = round (p/2^d) (q/2^d) (x/2^d) := by
  simp only [round, lower_project, upper_project]

/-- If the maximizing high remnant equals the high bound, the payload plays its own game. -/
theorem upper_split {d s a x p : Nat} (hx : x < 2^d) (hp : p < 2^d)
    (tight : upper a s = s ^^^ a) :
    upper (block d a p) (block d s x) = block d (s ^^^ a) (upper p x) := by
  obtain ⟨v,hv,he⟩ := upper_attained (block d a p) (block d s x)
  have hh := upper_project (block d a p) (block d s x) d
  rw [he, Nat.xor_div_two_pow, block_div _ _ _ hx, block_div _ _ _ hp, tight] at hh
  have hi := congrArg (fun k => s ^^^ k) hh
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at hi
  have split := split_block d v
  rw [hi] at split
  have hlo : v % 2^d ≤ p := by unfold block at hv split; omega
  have hmod := Nat.mod_lt v (Nat.two_pow_pos d)
  apply Nat.le_antisymm
  · rw [he, ← split, xor_block _ _ _ _ _ hx hmod]
    exact Nat.add_le_add_left (le_upper _ _ _ hlo) _
  · obtain ⟨k,hk,ek⟩ := upper_attained p x
    have h := le_upper (block d s x) (block d a p) (block d a k) (Nat.add_le_add_left hk _)
    rwa [xor_block _ _ _ _ _ hx (by omega), ← ek] at h

/-- If the minimizing high remnant equals the high bound, the payload plays its own game. -/
theorem lower_split {d s a x p : Nat} (hx : x < 2^d) (hp : p < 2^d)
    (tight : lower a s = s ^^^ a) :
    lower (block d a p) (block d s x) = block d (s ^^^ a) (lower p x) := by
  obtain ⟨v,hv,he⟩ := lower_attained (block d a p) (block d s x)
  have hh := lower_project (block d a p) (block d s x) d
  rw [he, Nat.xor_div_two_pow, block_div _ _ _ hx, block_div _ _ _ hp, tight] at hh
  have hi := congrArg (fun k => s ^^^ k) hh
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at hi
  have split := split_block d v
  rw [hi] at split
  have hlo : v % 2^d ≤ p := by unfold block at hv split; omega
  have hmod := Nat.mod_lt v (Nat.two_pow_pos d)
  apply Nat.le_antisymm
  · obtain ⟨k,hk,ek⟩ := lower_attained p x
    have h := lower_le (block d s x) (block d a p) (block d a k) (Nat.add_le_add_left hk _)
    rwa [xor_block _ _ _ _ _ hx (by omega), ← ek] at h
  · rw [he, ← split, xor_block _ _ _ _ _ hx hmod]
    exact Nat.add_le_add_left (lower_le _ _ _ hlo) _


theorem upper_disjoint {x p : Nat} (h : x &&& p = 0) : upper p x = x ^^^ p := by
  obtain ⟨k,hk,he⟩ := upper_attained p x
  have a := xor_add_identity x p
  have b := xor_add_identity x k
  have c := le_upper x p p (Nat.le_refl _)
  omega

theorem lower_subset {x q : Nat} (h : x &&& q = q) : lower q x = x ^^^ q := by
  obtain ⟨k,hk,he⟩ := lower_attained q x
  have a := xor_add_identity x q
  have b := xor_add_identity (x ^^^ k) k
  simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at b
  have c := lower_le x q q (Nat.le_refl _)
  omega

/-- Add absent data bits, remove present ones, and preserve the two low reserve bits. -/
theorem data_round {s p q r : Nat} (hr : r < 4) (hp : s &&& p = 0)
    (hq : (s ^^^ p) &&& q = q) :
    round (4*p) (4*q) (4*s+r) = 4*((s ^^^ p) ^^^ q)+r := by
  have a := upper_split (d:=2) (x:=r) (p:=0) hr (by decide) (upper_disjoint hp)
  have b := lower_split (d:=2) (x:=r) (p:=0) hr (by decide) (lower_subset hq)
  simp only [block,Nat.reducePow,Nat.add_zero,upper,lower] at a b
  exact congrArg (lower (4*q)) a |>.trans b

theorem clause_test (s a : Nat) :
    round (4*a) (4*a+1) (4*s+2) = 4*s+2 ↔ s &&& a = 0 := by
  constructor
  · intro h
    have eq := round_project 2 (4*a) (4*a+1) (4*s+2)
    rw [h] at eq
    simp only [Nat.reducePow] at eq
    have ha : 4*a/4=a := by omega
    have hb : (4*a+1)/4=a := by omega
    have hs : (4*s+2)/4=s := by omega
    rw [ha,hb,hs] at eq
    rw [eq]
    exact lower_disjoint _ _
  · intro h
    have a₁ := upper_split (d:=2) (x:=2) (p:=0) (by decide) (by decide) (upper_disjoint h)
    have hq : (s ^^^ a) &&& a = a := by
      apply Nat.eq_of_testBit_eq
      intro i
      have e := congrArg (fun z : Nat => z.testBit i) h
      simp only [Nat.testBit_and,Nat.zero_testBit] at e
      cases hs : s.testBit i <;> cases ha : a.testBit i <;> simp_all
    have a₂ := lower_split (d:=2) (x:=2) (p:=1) (by decide) (by decide) (lower_subset hq)
    have hb : lower 1 2 = 2 := by decide
    simp only [block,Nat.reducePow,Nat.add_zero,upper,hb,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at a₁ a₂
    exact congrArg (lower (4*a+1)) a₁ |>.trans a₂

theorem clause_drops {s a : Nat} (fail : s &&& a ≠ 0) :
    round (4*a) (4*a+1) (4*s+2) < 4*s+2 :=
  Nat.lt_of_le_of_ne (matching_reply _ _ _ (by omega)) (fun h => fail ((clause_test _ _).1 h))

end UnaryGarden
