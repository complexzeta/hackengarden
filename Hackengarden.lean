import Std

/-!
# Hackengarden with binary stem heights

GardenQBF.quantified_cnf_equivalence proves the two directions of the reduction
with explicit polynomial resource witnesses. GardenQBF.promised_reduction gives
the balanced unit-blossom restriction and the outcome for Right moving first.
DyadicGarden.move_is_ordinal_sum identifies the move relation with the ordinary
disjunctive sum of ordinal sums. The README lists the cost model and encodings.
-/

/-! ## XorBounds -/

namespace XorBounds

/-- Largest legal result after changing a score by a remnant in [0,p]. -/
def upper : Nat → Nat → Nat
  | 0, x => x
  | p + 1, x => max (upper p x) (x ^^^ (p + 1))

/-- Smallest legal result after changing a score by a remnant in [0,p]. -/
def lower : Nat → Nat → Nat
  | 0, x => x
  | p + 1, x => min (lower p x) (x ^^^ (p + 1))

theorem le_upper (x p v : Nat) (hv : v ≤ p) : x ^^^ v ≤ upper p x := by
  induction p with
  | zero =>
    have : v = 0 := by omega
    simp [this, upper]
  | succ p ih =>
    simp only [upper]
    by_cases h : v ≤ p
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · have : v = p + 1 := by omega
      rw [this]
      exact Nat.le_max_right _ _

theorem lower_le (x p v : Nat) (hv : v ≤ p) : lower p x ≤ x ^^^ v := by
  induction p with
  | zero =>
    have : v = 0 := by omega
    simp [this, lower]
  | succ p ih =>
    simp only [lower]
    by_cases h : v ≤ p
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih h)
    · have : v = p + 1 := by omega
      rw [this]
      exact Nat.min_le_right _ _

theorem upper_attained (p x : Nat) : ∃ v ≤ p, upper p x = x ^^^ v := by
  induction p with
  | zero => exact ⟨0, Nat.le_refl _, by simp [upper]⟩
  | succ p ih =>
    obtain ⟨v, hv, he⟩ := ih
    by_cases h : upper p x ≤ x ^^^ (p+1)
    · exact ⟨p+1, Nat.le_refl _, Nat.max_eq_right h⟩
    · exact ⟨v, by omega, (Nat.max_eq_left (by omega)).trans he⟩

theorem lower_attained (p x : Nat) : ∃ v ≤ p, lower p x = x ^^^ v := by
  induction p with
  | zero => exact ⟨0, Nat.le_refl _, by simp [lower]⟩
  | succ p ih =>
    obtain ⟨v, hv, he⟩ := ih
    by_cases h : lower p x ≤ x ^^^ (p+1)
    · exact ⟨v, by omega, (Nat.min_eq_left h).trans he⟩
    · exact ⟨p+1, Nat.le_refl _, Nat.min_eq_right (by omega)⟩

theorem matching_reply (p q x : Nat) (hpq : p ≤ q) :
    lower q (upper p x) ≤ x := by
  obtain ⟨v, hv, he⟩ := upper_attained p x
  have h := lower_le (upper p x) q v (Nat.le_trans hv hpq)
  simpa [he, Nat.xor_assoc] using h

theorem echo (p q x : Nat) (hpq : p ≤ q) :
    x ≤ upper q (lower p x) := by
  obtain ⟨v, hv, he⟩ := lower_attained p x
  have h := le_upper (lower p x) q v (Nat.le_trans hv hpq)
  simpa [he, Nat.xor_assoc] using h

theorem lower_eq_zero_iff (p x : Nat) : lower p x = 0 ↔ x ≤ p := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := lower_attained p x
    have hz : x ^^^ v = 0 := he.symm.trans h
    have heq := congrArg (fun n : Nat => n ^^^ v) hz
    have hxv : x = v := by simpa [Nat.xor_assoc] using heq
    omega
  · intro h
    have h' := lower_le x p x h
    simp only [Nat.xor_self] at h'
    omega



/-- When increasing an input reverses its XOR comparison, the same
    output can be recovered by strictly decreasing the remnant. -/
theorem xor_cross (x y v : Nat) (hlt : x < y) :
    x ^^^ v < y ^^^ v ∨ (x ^^^ y) ^^^ v < v := by
  induction y using Nat.strongRecOn generalizing x v with
  | ind y ih =>
    by_cases h : x / 2 < y / 2
    · have hrec := ih (y/2) (by omega) (x/2) (v/2) h
      rcases hrec with ha | hb
      · left
        rw [← Nat.xor_div_two, ← Nat.xor_div_two] at ha
        omega
      · right
        have hh : ((x ^^^ y) ^^^ v) / 2 < v / 2 := by
          simpa only [Nat.xor_div_two] using hb
        omega
    · have hh : x / 2 = y / 2 := by omega
      have hxy : x ^^^ y = 1 := by
        have hdiv : (x ^^^ y) / 2 = 0 := by simp [Nat.xor_div_two, hh]
        have hodd := (Nat.xor_mod_two_eq_one (a := x) (b := y)).2 (by omega)
        omega
      by_cases hv : v % 2 = 0
      · left
        have hd : (x ^^^ v) / 2 = (y ^^^ v) / 2 := by simp only [Nat.xor_div_two, hh]
        have hx := (Nat.xor_mod_two_eq_one (a := x) (b := v))
        have hy := (Nat.xor_mod_two_eq_one (a := y) (b := v))
        omega
      · right
        rw [hxy]
        have hd : (1 ^^^ v) / 2 = v / 2 := by simp [Nat.xor_div_two]
        have hl := (Nat.xor_mod_two_eq_one (a := 1) (b := v))
        omega

private theorem mirror_cancel (x y v : Nat) : y ^^^ ((x ^^^ y) ^^^ v) = x ^^^ v := by
  rw [Nat.xor_comm x y]
  simp [← Nat.xor_assoc]

theorem upper_mono (p x y : Nat) (hxy : x ≤ y) : upper p x ≤ upper p y := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨v, hv, h⟩ := upper_attained p x
  rw [h]
  rcases xor_cross x y v (by omega) with ha | hb
  · exact Nat.le_trans (by omega) (le_upper y p v hv)
  · have h' := le_upper y p ((x ^^^ y) ^^^ v) (by omega)
    rwa [mirror_cancel] at h'

theorem lower_mono (p x y : Nat) (hxy : x ≤ y) : lower p x ≤ lower p y := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨v, hv, h⟩ := lower_attained p y
  rw [h]
  rcases xor_cross x y v (by omega) with ha | hb
  · exact Nat.le_trans (lower_le x p v hv) (by omega)
  · have h' := lower_le x p ((x ^^^ y) ^^^ v) (by omega)
    simpa [← Nat.xor_assoc] using h'

private theorem divide_mono {a b d : Nat} (hab : a ≤ b) (hd : 0 < d) :
    a / d ≤ b / d :=
  (Nat.le_div_iff_mul_le hd).2 (Nat.le_trans (Nat.div_mul_le_self a d) hab)

theorem upper_project (p x n : Nat) :
    upper p x / 2^n = upper (p / 2^n) (x / 2^n) := by
  have hpos := Nat.two_pow_pos n
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := upper_attained p x
    rw [he, Nat.xor_div_two_pow]
    exact le_upper _ _ _ (divide_mono hv hpos)
  · obtain ⟨v, hv, he⟩ := upper_attained (p / 2^n) (x / 2^n)
    have h := le_upper x p (v * 2^n) ((Nat.le_div_iff_mul_le hpos).1 hv)
    have hh := divide_mono h hpos
    rwa [Nat.xor_div_two_pow, Nat.mul_div_cancel _ hpos, ← he] at hh

theorem lower_project (p x n : Nat) :
    lower p x / 2^n = lower (p / 2^n) (x / 2^n) := by
  have hpos := Nat.two_pow_pos n
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := lower_attained (p / 2^n) (x / 2^n)
    have h := lower_le x p (v * 2^n) ((Nat.le_div_iff_mul_le hpos).1 hv)
    have hh := divide_mono h hpos
    rwa [Nat.xor_div_two_pow, Nat.mul_div_cancel _ hpos, ← he] at hh
  · obtain ⟨v, hv, he⟩ := lower_attained p x
    rw [he, Nat.xor_div_two_pow]
    exact lower_le _ _ _ (divide_mono hv hpos)

theorem odd_lower_even (p x : Nat) (hp : p % 2 = 1) : lower p x % 2 = 0 := by
  obtain ⟨v, hv, he⟩ := lower_attained p x
  have hd : (v ^^^ 1) / 2 = v / 2 := by simp [Nat.xor_div_two]
  have h' := lower_le x p (v ^^^ 1) (by omega)
  rw [← Nat.xor_assoc, ← he] at h'
  have hd' : (lower p x ^^^ 1) / 2 = lower p x / 2 := by simp [Nat.xor_div_two]
  have hl := Nat.xor_mod_two_eq_one (a := lower p x) (b := 1)
  omega

theorem bit_div_mod (x i : Nat) : x.testBit i = decide (x/2^i%2=1) := by
  have h := Nat.testBit_div_two_pow (n:=i) x 0
  simpa only [Nat.zero_add,Nat.testBit_zero] using h.symm

theorem lower_disjoint (p x : Nat) : lower p x &&& p = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : p.testBit i = true
  · have hp : (p / 2^i) % 2 = 1 := by simpa [bit_div_mod] using h
    have hclear := odd_lower_even (p / 2^i) (x / 2^i) hp
    rw [← lower_project] at hclear
    have hz : (lower p x).testBit i = false := by simp [bit_div_mod, hclear]
    simp [hz]
  · have hfalse : p.testBit i = false := by cases hh : p.testBit i <;> simp_all
    simp [hfalse]

theorem xor_add_identity (x y : Nat) : (x ^^^ y) + 2*(x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x
      simp
    · have hh := ih (x/2) (by omega) (y/2)
      rw [← Nat.xor_div_two, ← Nat.and_div_two] at hh
      have hxor := Nat.xor_mod_two_eq_one (a := x) (b := y)
      have hand := Nat.and_mod_two_eq_one (a := x) (b := y)
      omega

theorem disjoint_fixed (p y : Nat) (hy : y &&& p = 0) : lower p (upper p y) = y := by
  apply Nat.le_antisymm (matching_reply p p y (Nat.le_refl p))
  obtain ⟨v, hv, he⟩ := lower_attained p (upper p y)
  have hbig := le_upper y p p (Nat.le_refl p)
  have hid := xor_add_identity y p
  have hrecover := xor_add_identity (lower p (upper p y)) v
  have hx : lower p (upper p y) ^^^ v = upper p y := by simp [he, Nat.xor_assoc]
  rw [hx] at hrecover
  omega

/-- The prescribed matching pair rounds down to the greatest permitted submask. -/
theorem clause_floor (p x : Nat) :
    lower p (upper p x) ≤ x ∧
    lower p (upper p x) &&& p = 0 ∧
    ∀ y, y ≤ x → y &&& p = 0 → y ≤ lower p (upper p x) := by
  refine ⟨matching_reply p p x (Nat.le_refl _), lower_disjoint _ _, ?_⟩
  intro y hy hbits
  have h := lower_mono p _ _ (upper_mono p y x hy)
  rwa [disjoint_fixed p y hbits] at h

/-- The parity encoding that separates the colors' physical stem heights. -/
theorem separate_parity (p q x : Nat) :
    lower (2*q+1) (upper (2*p) (2*x)) = 2 * lower q (upper p x) := by
  have htop := lower_project (2*q+1) (upper (2*p) (2*x)) 1
  have hu := upper_project (2*p) (2*x) 1
  have hp : 2*p / 2 = p := by omega
  have hx : 2*x / 2 = x := by omega
  have hq : (2*q+1) / 2 = q := by omega
  simp only [Nat.pow_one, hp, hx] at hu
  simp only [Nat.pow_one, hq, hu] at htop
  have hzero := odd_lower_even (2*q+1) (upper (2*p) (2*x)) (by omega)
  omega
end XorBounds

/-! ## Blocks -/

namespace XorBounds

theorem upper_zero (p : Nat) : upper p 0 = p := by
  obtain ⟨v, hv, he⟩ := upper_attained p 0
  have h := le_upper 0 p p (Nat.le_refl p)
  simp at he h
  omega

theorem upper_fits (n p x : Nat) (hp : p < 2^n) (hx : x < 2^n) :
    upper p x < 2^n := by
  obtain ⟨v, hv, he⟩ := upper_attained p x
  rw [he]
  exact Nat.xor_lt_two_pow hx (by omega)

def block (d t y : Nat) := 2^d * t + y

theorem block_div (d t y : Nat) (hy : y < 2^d) : block d t y / 2^d = t := by
  simp [block, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy]

theorem block_mod (d t y : Nat) (hy : y < 2^d) : block d t y % 2^d = y := by
  simp [block, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

theorem split_block (d y : Nat) : block d (y / 2^d) (y % 2^d) = y := by
  exact Nat.div_add_mod y (2^d)

theorem xor_block (d t s a b : Nat) (ha : a < 2^d) (hb : b < 2^d) :
    block d t a ^^^ block d s b = block d (t ^^^ s) (a ^^^ b) := by
  rw [← split_block d (block d t a ^^^ block d s b)]
  simp only [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, block_div d t a ha,
    block_div d s b hb, block_mod d t a ha, block_mod d s b hb]

theorem upper_tagged (d t p x : Nat) (hp : p < 2^d) (hx : x < 2^d) :
    upper (block d t p) x = block d t (upper p x) := by
  have trans (v : Nat) (hv : v < 2^d) : x ^^^ block d t v = block d t (x ^^^ v) := by
    simpa [block] using xor_block d 0 t x v hx hv
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := upper_attained (block d t p) x
    have hh := upper_project (block d t p) x d
    rw [he, Nat.xor_div_two_pow, Nat.div_eq_of_lt hx, block_div _ _ _ hp,
        Nat.zero_xor, upper_zero] at hh
    have split := split_block d v
    rw [hh] at split
    have hlow : v % 2^d ≤ p := by unfold block at hv split; omega
    rw [he, ← split, trans _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    exact Nat.add_le_add_left (le_upper _ _ _ hlow) _
  · obtain ⟨v, hv, he⟩ := upper_attained p x
    have hh := le_upper x (block d t p) (block d t v) (Nat.add_le_add_left hv _)
    rwa [trans v (by omega), ← he] at hh

theorem lower_tagged (d t q y : Nat) (hq : q < 2^d) (hy : y < 2^d) :
    lower (block d t q) (block d t y) = lower q y := by
  have trans (v : Nat) (hv : v < 2^d) : block d t y ^^^ block d t v = y ^^^ v := by
    simpa [block] using xor_block d t t y v hy hv
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := lower_attained q y
    have hh := lower_le (block d t y) (block d t q) (block d t v) (Nat.add_le_add_left hv _)
    rwa [trans v (by omega), ← he] at hh
  · obtain ⟨v, hv, he⟩ := lower_attained (block d t q) (block d t y)
    have hh := lower_project (block d t q) (block d t y) d
    rw [he, Nat.xor_div_two_pow, block_div _ _ _ hy, block_div _ _ _ hq,
        (lower_eq_zero_iff t t).2 (Nat.le_refl _)] at hh
    have hvtop : v / 2^d = t := by
      have hh' := congrArg (fun k : Nat => t ^^^ k) hh
      simpa [← Nat.xor_assoc] using hh'
    have split := split_block d v
    rw [hvtop] at split
    have hlow : v % 2^d ≤ q := by unfold block at split hv; omega
    rw [he, ← split, trans _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    exact lower_le _ _ _ hlow

def tag (i : Nat) := 2^(i+1)

private theorem small_disjoint_power (k v : Nat) (hv : v < 2^k) : 2^k &&& v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases he : k = i
  · subst i
    simp [Nat.testBit_lt_two_pow hv]
  · simp [Nat.testBit_two_pow, he]

theorem echo_off_tag (i j : Nat) (hne : i ≠ j) :
    tag i < upper (tag j) (lower (tag j) (tag i)) := by
  by_cases less : i < j
  · have h : tag i ≤ tag j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [(lower_eq_zero_iff _ _).2 h, upper_zero]
    exact (Nat.pow_lt_pow_iff_right (by decide)).2 (by omega)
  · have htag : tag j < tag i := (Nat.pow_lt_pow_iff_right (by decide)).2 (by omega)
    obtain ⟨v, hv, he⟩ := lower_attained (tag j) (tag i)
    have hdis := small_disjoint_power (i+1) v (Nat.lt_of_le_of_lt hv htag)
    have hsum := xor_add_identity (tag i) v
    change tag i &&& v = 0 at hdis
    have hlo := lower_le (tag i) (tag j) 0 (Nat.zero_le _)
    simp at hlo
    have hlow : lower (tag j) (tag i) = tag i := by omega
    rw [hlow]
    have hd := small_disjoint_power (i+1) (tag j) htag
    change tag i &&& tag j = 0 at hd
    have hs := xor_add_identity (tag i) (tag j)
    have hb := le_upper (tag i) (tag j) (tag j) (Nat.le_refl _)
    have hpos := Nat.two_pow_pos (j+1)
    change 0 < tag j at hpos
    omega

theorem positive_attack (i x : Nat) (hx : 0 < x) : tag i < upper (tag i) x := by
  have hpow : 1 < tag i := by
    change 2^0 < 2^(i+1)
    exact (Nat.pow_lt_pow_iff_right (by decide)).2 (by omega)
  have hd := small_disjoint_power (i+1) 1 hpow
  change tag i &&& 1 = 0 at hd
  have hs := xor_add_identity (tag i) 1
  have hu := le_upper 1 (tag i) (tag i) (Nat.le_refl _)
  rw [Nat.xor_comm] at hu
  have hm := upper_mono (tag i) 1 x hx
  omega

end XorBounds

/-! ## Suits -/

namespace SuitedGame
open XorBounds

structure Card (d : Nat) where
  suit : Nat
  payload : Fin (2^d)

def Card.mask (a : Card d) := block d (tag a.suit) a.payload.val

theorem Card.high (a : Card d) : a.mask / 2^d = tag a.suit :=
  block_div _ _ _ a.payload.isLt

/-- Pick any occurrence of a card, keeping every other occurrence. -/
inductive Pick {α : Type} (a : α) : List α → List α → Prop
  | head (xs) : Pick a (a :: xs) xs
  | tail (b) {xs ys} : Pick a xs ys → Pick a (b :: xs) (b :: ys)

theorem Pick.length {a : α} (h : Pick a xs ys) : xs.length = ys.length + 1 := by
  induction h with
  | head => simp
  | tail b h ih => simp [ih]

/-- An attacking win includes the first card and a winning continuation
    for every permitted responding card. At exhaustion the score must be positive. -/
inductive Wins {α : Type} (allow : α → α → Prop) (round : α → α → Nat → Nat) :
    List α → List α → Nat → Prop
  | done {x} : 0 < x → Wins allow round [] [] x
  | move {a xs xs' ys x} : Pick a xs xs' →
      (∀ b ys', Pick b ys ys' → allow a b → Wins allow round xs' ys' (round a b x)) →
      Wins allow round xs ys x

abbrev Free {d : Nat} := @Wins (Card d) (fun _ _ => True)
  (fun a b x => lower b.mask (upper a.mask x))
abbrev Suited {d : Nat} := @Wins (Card d) (fun a b => a.suit = b.suit)
  (fun a b x => lower b.payload.val (upper a.payload.val x))

def hit (s k : Nat) : Nat := if s = k then 1 else 0

def count (k : Nat) : List (Card d) → Nat
  | [] => 0
  | a :: xs => count k xs + hit a.suit k

def Balanced (xs ys : List (Card d)) := ∀ k, count k ys = count k xs
def Owed (xs ys : List (Card d)) (t : Nat) :=
  ∀ k, count k ys = count k xs + hit t k

theorem Pick.count_eq {a : Card d} (h : Pick a xs xs') (k : Nat) :
    count k xs = count k xs' + hit a.suit k := by
  induction h with
  | head => rfl
  | tail b h ih => simp only [count, ih]; omega

private theorem find_pick {k : Nat} {xs : List (Card d)} (h : 0 < count k xs) :
    ∃ a xs', Pick a xs xs' ∧ a.suit = k := by
  induction xs with
  | nil => simp [count] at h
  | cons a xs ih =>
    by_cases he : a.suit = k
    · exact ⟨a, xs, .head _, he⟩
    · obtain ⟨b, xs', hb, hbk⟩ := ih (by simpa [count, hit, he] using h)
      exact ⟨b, a :: xs', .tail _ hb, hbk⟩

private theorem after_open {a : Card d} (h : Balanced xs ys) (ha : Pick a xs xs') :
    Owed xs' ys a.suit := fun k => (h k).trans (ha.count_eq k)

private theorem after_match {b : Card d} (h : Owed xs ys t) (hb : Pick b ys ys')
    (he : b.suit = t) : Balanced xs ys' := by
  intro k
  have h₁ := h k
  have h₂ := hb.count_eq k
  rw [he] at h₂
  omega

private theorem echo_available {b : Card d} (h : Owed xs ys t)
    (hb : Pick b ys ys') (hne : b.suit ≠ t) :
    ∃ a xs', Pick a xs xs' ∧ a.suit = b.suit := by
  apply find_pick
  have h₁ := h b.suit
  have h₂ := hb.count_eq b.suit
  simp [hit, Ne.symm hne] at h₁ h₂
  omega

private theorem after_echo {a b : Card d} (h : Owed xs ys t) (hb : Pick b ys ys')
    (ha : Pick a xs xs') (he : a.suit = b.suit) : Owed xs' ys' t := by
  intro k
  have h₁ := h k
  have h₂ := hb.count_eq k
  have h₃ := ha.count_eq k
  rw [he] at h₃
  omega

/-- One attack of suit t is missing and the high score already exceeds its tag.
    The statement is made just before the responder chooses a card. -/
private def Pending (d n : Nat) : Prop :=
  ∀ (xs ys : List (Card d)) (t y : Nat), ys.length = n → Owed xs ys t →
    tag t < y / 2^d →
    ∀ b ys', Pick b ys ys' → Free xs ys' (lower b.mask y)

private theorem positive_of_pending (h : Pending d n) {xs ys : List (Card d)}
    (hlen : ys.length = n) (bal : Balanced xs ys) (hx : 0 < x / 2^d) :
    Free xs ys x := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact .done (Nat.lt_of_lt_of_le hx (Nat.div_le_self _ _))
    | cons b bs =>
      have hh := bal b.suit
      simp [count, hit] at hh
  | cons a as' =>
    apply Wins.move (Pick.head as')
    intro b bs hb _
    apply h as' ys a.suit (upper a.mask x) hlen (after_open bal (.head _)) _ b bs hb
    rw [upper_project, a.high]
    exact positive_attack a.suit _ hx

private theorem pending_all (d n : Nat) : Pending d n := by
  induction n with
  | zero =>
    intro xs ys t y hlen _ _ b bs hb
    have hh := hb.length
    omega
  | succ n ih =>
    intro xs ys t y hlen owed lead b bs hb
    have hh := hb.length
    have small : bs.length = n := by omega
    by_cases he : b.suit = t
    · apply positive_of_pending ih small (after_match owed hb he)
      rw [lower_project, b.high, he]
      have hn := lower_eq_zero_iff (tag t) (y / 2^d)
      omega
    · obtain ⟨a, as', ha, same⟩ := echo_available owed hb he
      apply Wins.move ha
      intro c cs hc _
      apply ih as' bs t (upper a.mask (lower b.mask y)) small (after_echo owed hb ha same) _ c cs hc
      rw [upper_project, lower_project, a.high, b.high, same]
      exact Nat.lt_of_lt_of_le lead (echo _ _ _ (Nat.le_refl _))

private theorem deviation {a b : Card d} (bal : Balanced xs ys)
    (ha : Pick a xs xs') (hb : Pick b ys ys') (diff : a.suit ≠ b.suit) (hx : x < 2^d) :
    Free xs' ys' (lower b.mask (upper a.mask x)) := by
  have owed := after_open bal ha
  obtain ⟨e, es, he, same⟩ := echo_available owed hb (Ne.symm diff)
  apply Wins.move he
  intro c cs hc _
  apply pending_all d ys'.length es ys' a.suit _ rfl (after_echo owed hb he same) _ c cs hc
  rw [upper_project, lower_project, upper_project, e.high, b.high, a.high, same,
      Nat.div_eq_of_lt hx, upper_zero]
  exact echo_off_tag a.suit b.suit diff

theorem matched_round {a b : Card d} (same : a.suit = b.suit) (hx : x < 2^d) :
    lower b.mask (upper a.mask x) = lower b.payload.val (upper a.payload.val x) := by
  unfold Card.mask
  rw [upper_tagged _ _ _ _ a.payload.isLt hx, same]
  apply lower_tagged _ _ _ _ b.payload.isLt (upper_fits _ _ _ a.payload.isLt hx)

private theorem next_fits (a b : Card d) (hx : x < 2^d) :
    lower b.payload.val (upper a.payload.val x) < 2^d := by
  have h := lower_le (upper a.payload.val x) b.payload.val 0 (Nat.zero_le _)
  simp only [Nat.xor_zero] at h
  exact Nat.lt_of_le_of_lt h (upper_fits _ _ _ a.payload.isLt hx)

/-- Giving each suit a distinct even power-of-two tag enforces following suit
    in the numerical game. Both hands may repeat suits and payloads arbitrarily. -/
theorem suit_equivalence {xs ys : List (Card d)} (hbal : Balanced xs ys) (hinput : x < 2^d) :
    Free xs ys x ↔ Suited xs ys x := by
  generalize hn : ys.length = n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro hw
      cases hw with
      | done hz => exact .done hz
      | move ha replies =>
        apply Wins.move ha
        intro b bs hb same
        have hl := hb.length
        have hs := after_match (after_open hbal ha) hb (Eq.symm same)
        have hf := replies b bs hb trivial
        rw [matched_round same hinput] at hf
        exact (ih bs.length (by omega) hs (next_fits _ _ hinput) rfl).1 hf
    · intro hw
      cases hw with
      | done hz => exact .done hz
      | @move a as' ars bs z ha replies =>
        apply Wins.move ha
        intro b br hb _
        by_cases same : a.suit = b.suit
        · have hl := hb.length
          have hs := after_match (after_open hbal ha) hb (Eq.symm same)
          rw [matched_round same hinput]
          exact (ih br.length (by omega) hs (next_fits _ _ hinput) rfl).2 (replies b br hb same)
        · exact deviation hbal ha hb same hinput

end SuitedGame

/-! ## LegalCuts -/

namespace SuitedGame
open XorBounds

/-- The numerical game with explicit legal XOR remnants and arbitrary card choice. -/
inductive LegalWin {α : Type} (p q : α → Nat) : List α → List α → Nat → Prop
  | done {x} : 0 < x → LegalWin p q [] [] x
  | move {a xs xs' ys x v} : Pick a xs xs' → v ≤ p a →
      (∀ b ys', Pick b ys ys' → ∀ w, w ≤ q b →
        LegalWin p q xs' ys' ((x ^^^ v) ^^^ w)) → LegalWin p q xs ys x

abbrev Extreme {α : Type} (p q : α → Nat) :=
  @Wins α (fun _ _ => True) (fun a b x => lower (q b) (upper (p a) x))

theorem extreme_mono {p q : α → Nat} (h : Extreme p q xs ys x) (hxy : x ≤ y) :
    Extreme p q xs ys y := by
  induction h generalizing y with
  | done h => exact .done (Nat.lt_of_lt_of_le h hxy)
  | move ha replies ih =>
    apply Wins.move ha
    intro b bs hb ht
    apply ih b bs hb ht
    apply lower_mono
    exact upper_mono _ _ _ hxy

theorem legal_iff_extreme {p q : α → Nat} {xs ys : List α} {x : Nat} :
    LegalWin p q xs ys x ↔ Extreme p q xs ys x := by
  generalize hn : ys.length = n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro hw
      cases hw with
      | @move a as' ars bs z v ha hv replies =>
        apply Wins.move ha
        intro b br hb _
        obtain ⟨w, hbound, he⟩ := lower_attained (q b) (x ^^^ v)
        have hl := hb.length
        have h := (ih br.length (by omega) rfl).1 (replies b br hb w hbound)
        rw [← he] at h
        exact extreme_mono h (lower_mono _ _ _ (le_upper _ _ _ hv))
      | done hz => exact .done hz
    · intro hw
      cases hw with
      | @move a as' ars bs z ha replies =>
        obtain ⟨v, hv, he⟩ := upper_attained (p a) x
        apply LegalWin.move ha hv
        intro b br hb w hw
        have h := replies b br hb trivial
        rw [he] at h
        have hl := hb.length
        exact (ih br.length (by omega) rfl).2 (extreme_mono h (lower_le _ _ _ hw))
      | done hz => exact .done hz

private theorem double_extreme_iff {p q : α → Nat} {xs ys : List α} {x : Nat} :
    Extreme (fun a => 2*p a) (fun b => 2*q b+1) xs ys (2*x) ↔ Extreme p q xs ys x := by
  generalize hn : ys.length = n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro hw
      cases hw with
      | done hz => exact .done (by omega)
      | move ha replies =>
        apply Wins.move ha
        intro b br hb _
        have h := replies b br hb trivial
        simp only [separate_parity] at h
        have hl := hb.length
        exact (ih br.length (by omega) rfl).1 h
    · intro hw
      cases hw with
      | done hz => exact .done (by omega)
      | move ha replies =>
        apply Wins.move ha
        intro b br hb _
        simp only [separate_parity]
        have hl := hb.length
        exact (ih br.length (by omega) rfl).2 (replies b br hb trivial)

/-- Ordinary tagged cards with all remnants legal, opposite mask parities
    and no restrictions on the response implement the payload game with suits. -/
theorem tagged_legal_iff_suited {xs ys : List (Card d)} {x : Nat}
    (bal : Balanced xs ys) (hx : x < 2^d) :
    LegalWin (fun a : Card d => 2 * a.mask) (fun b : Card d => 2 * b.mask + 1)
      xs ys (2*x) ↔ Suited xs ys x :=
  legal_iff_extreme.trans (double_extreme_iff.trans (suit_equivalence bal hx))

end SuitedGame

/-! ## Gates -/

namespace VariableGates
open XorBounds

theorem full_xor (n x : Nat) (hx : x < 2^n) : (2^n-1) ^^^ x = 2^n - 1 - x := by
  have he : 2^n - 1 - x = 2^n - (x+1) := by omega
  rw [he]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hx]
  by_cases hi : i < n
  · cases x.testBit i <;> simp [hi]
  · have hn : x < 2^i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hn]

private theorem full_lower (n q : Nat) (hq : q < 2^n) : lower q (2^n-1) = 2^n-1-q := by
  obtain ⟨v, hv, he⟩ := lower_attained q (2^n-1)
  have h := lower_le (2^n-1) q q (Nat.le_refl _)
  rw [full_xor n v (by omega)] at he
  rw [full_xor n q hq] at h
  omega

theorem full_upper (n p x : Nat) (hp : p < 2^n) (hx : x < 2^n)
    (hreach : 2^n-1-x ≤ p) : upper p x = 2^n-1 := by
  have h := le_upper x p ((2^n-1) ^^^ x) (by rwa [full_xor n x hx])
  have he : x ^^^ ((2^n-1) ^^^ x) = 2^n-1 := by
    rw [Nat.xor_comm (2^n-1) x]
    simp [← Nat.xor_assoc]
  rw [he] at h
  have hh := upper_fits _ _ _ hp hx
  omega

/-- The k low bits are payload; the next r bits of both masks are all ones. -/
def cap (k r p : Nat) := block k (2^r-1) p

private theorem cap_base (k r : Nat) : 2^k * (2^r-1) + 2^k = 2^(k+r) := by
  rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
  have h : 2^k ≤ 2^k * 2^r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem capped_round (k r p q x : Nat) (hp : p < 2^k) (hq : q < 2^k) (hx : x < 2^(k+r)) :
    lower (cap k r q) (upper (cap k r p) x) =
      if x < 2^k then lower q (upper p x) else 2^k-1-q := by
  by_cases hl : x < 2^k
  · rw [if_pos hl]
    unfold cap
    rw [upper_tagged _ _ _ _ hp hl, lower_tagged _ _ _ _ hq (upper_fits _ _ _ hp hl)]
  · rw [if_neg hl]
    have hb := cap_base k r
    have hp' : cap k r p < 2^(k+r) := by unfold cap block; omega
    have hq' : cap k r q < 2^(k+r) := by unfold cap block; omega
    rw [full_upper (k+r) _ _ hp' hx (by unfold cap block; omega), full_lower _ _ hq']
    unfold cap block
    omega

theorem upper_low (d t p y : Nat) (hp : p < 2^d) (hy : y < 2^d) :
    upper p (block d t y) = block d t (upper p y) := by
  have trans (v : Nat) (hv : v < 2^d) : block d t y ^^^ v = block d t (y ^^^ v) := by
    simpa [block] using xor_block d t 0 y v hy hv
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := upper_attained p (block d t y)
    rw [he, trans v (by omega)]
    exact Nat.add_le_add_left (le_upper _ _ _ hv) _
  · obtain ⟨v, hv, he⟩ := upper_attained p y
    have h := le_upper (block d t y) p v hv
    rwa [trans _ (by omega), ← he] at h

theorem lower_low (d t p y : Nat) (hp : p < 2^d) (hy : y < 2^d) :
    lower p (block d t y) = block d t (lower p y) := by
  have trans (v : Nat) (hv : v < 2^d) : block d t y ^^^ v = block d t (y ^^^ v) := by
    simpa [block] using xor_block d t 0 y v hy hv
  apply Nat.le_antisymm
  · obtain ⟨v, hv, he⟩ := lower_attained p y
    have h := lower_le (block d t y) p v hv
    rwa [trans _ (by omega), ← he] at h
  · obtain ⟨v, hv, he⟩ := lower_attained p (block d t y)
    rw [he, trans v (by omega)]
    exact Nat.add_le_add_left (lower_le _ _ _ hv) _

theorem clear_single (k x : Nat) (hx : x < 2 * 2^k) : lower (2^k) x = x - 2^k := by
  by_cases h : x < 2^k
  · rw [(lower_eq_zero_iff _ _).2 (by omega)]
    omega
  · have hy : x - 2^k < 2^k := by omega
    have he := lower_tagged k 1 0 (x - 2^k) (Nat.two_pow_pos _) hy
    simp [block, lower] at he
    have hx' : 2^k + (x - 2^k) = x := by omega
    rwa [hx'] at he

/-- A single low band in the gate. Crossing the threshold clears its bit. -/
theorem split_band (k p x : Nat) (hp : p < 2^k) (hx : x < 2 * 2^k) :
    lower (2^k) (upper p x) = if x < 2^k then 0 else upper p (x - 2^k) := by
  by_cases h : x < 2^k
  · rw [if_pos h]
    exact (lower_eq_zero_iff _ _).2 (Nat.le_of_lt (upper_fits _ _ _ hp h))
  · rw [if_neg h]
    have hy : x - 2^k < 2^k := by omega
    have he := upper_low k 1 p (x - 2^k) hp hy
    simp [block] at he
    have hx' : 2^k + (x - 2^k) = x := by omega
    rw [hx'] at he
    have hb := upper_fits k p (x-2^k) hp hy
    rw [he, clear_single k _ (by omega)]
    omega

/-- Equation (1) of the written reduction, also allowing any seed below T. -/
theorem existential_gate (k r seed x : Nat) (hk : seed < 2^k) (hx : x < 2^(k+1+r)) :
    lower (cap (k+1) r (2^k)) (upper (cap (k+1) r seed) x) =
      if x < 2^k then 0 else if x < 2^(k+1) then upper seed (x - 2^k) else 2^k-1 := by
  have hk' : 2^k < 2^(k+1) := (Nat.pow_lt_pow_iff_right (by decide)).2 (by omega)
  rw [capped_round _ _ _ _ _ (by omega) hk' hx]
  by_cases h : x < 2^(k+1)
  · rw [if_pos h, split_band k seed x hk (by simpa [Nat.pow_succ, Nat.mul_comm] using h)]
    simp [h]
  · have hn : ¬ x < 2^k := by omega
    rw [if_neg h, if_neg hn, if_neg h, Nat.pow_succ]
    omega

private theorem opening_band (k p q x : Nat) (hp : p < 2^k) (hq : q < 2^k)
    (hx : x < 2 * 2^k) :
    lower (2^k+q) (upper p x) = if x < 2^k then 0 else lower q (upper p (x-2^k)) := by
  by_cases h : x < 2^k
  · rw [if_pos h]
    have hu := upper_fits k p x hp h
    exact (lower_eq_zero_iff _ _).2 (by omega)
  · rw [if_neg h]
    have hy : x - 2^k < 2^k := by omega
    have hu := upper_low k 1 p (x - 2^k) hp hy
    have hd := lower_tagged k 1 q (upper p (x - 2^k)) hq (upper_fits k p _ hp hy)
    simp [block] at hu hd
    have he : 2^k + (x-2^k) = x := by omega
    rw [he] at hu
    rwa [hu]

private theorem negative_bit_in_upper_band (k u : Nat) (lo : 3*2^k ≤ u) (hi : u < 4*2^k) :
    lower (2^k) u = u-2^k := by
  have htwo : 2^(k+1) = 2^k*2 := Nat.pow_succ _ _
  have hpos := Nat.two_pow_pos k
  have hx : u-2^(k+1) < 2^(k+1) := by omega
  have he := lower_low (k+1) 1 (2^k) (u-2^(k+1)) (by omega) hx
  simp only [block, Nat.mul_one] at he
  have he' : 2^(k+1)+(u-2^(k+1)) = u := by omega
  rw [he', clear_single k (u-2^(k+1)) (by omega)] at he
  omega

/-- Both possible first replies in a universal suit. The high bits are encoded
    exactly as in the numerical construction, with F = 2^k and T = 2F. -/
theorem universal_open (k r x : Nat) (hx : x < 2^(k+3+r)) :
    let F := 2^k
    let T := 2*F
    let S := 4*F
    let y := upper (cap (k+3) r (T+F)) x
    let pos := lower (cap (k+3) r (S+F)) y
    let neg := lower (cap (k+3) r (S+T)) y
    (x < S → pos = 0 ∧ neg = 0) ∧
    (S ≤ x → (T ≤ pos ∧ pos < T+F) ∧ (F ≤ neg ∧ neg < T)) := by
  dsimp only
  have hf := Nat.two_pow_pos k
  have h1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
  have h2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ, h1]; omega
  have h3 : 2^(k+3) = 8*2^k := by rw [Nat.pow_succ, h2]; omega
  rw [capped_round _ _ _ _ _ (by omega) (by omega) hx,
      capped_round _ _ _ _ _ (by omega) (by omega) hx]
  by_cases h : x < 2^(k+3)
  · rw [if_pos h, if_pos h, ← h2]
    rw [opening_band (k+2) _ _ _ (by omega) (by omega) (by omega),
        opening_band (k+2) _ _ _ (by omega) (by omega) (by omega)]
    by_cases hs : x < 2^(k+2)
    · simp [hs] <;> omega
    · rw [if_neg hs, if_neg hs]
      let u := upper (2*2^k+2^k) (x-2^(k+2))
      have huhi : u < 2^(k+2) := upper_fits _ _ _ (by omega) (by omega)
      have hulo : 2*2^k+2^k ≤ u := by
        have hmon := upper_mono (2*2^k+2^k) 0 (x-2^(k+2)) (Nat.zero_le _)
        rwa [upper_zero] at hmon
      have hn : lower (2^k) u = u-2^k := negative_bit_in_upper_band k u (by omega) (by omega)
      have ht : lower (2*2^k) u = u-2*2^k := by
        rw [← h1]
        exact clear_single (k+1) u (by omega)
      change (_ → lower (2^k) u = 0 ∧ lower (2*2^k) u = 0) ∧
        (_ → (_ ≤ lower (2^k) u ∧ lower (2^k) u < _) ∧
        (_ ≤ lower (2*2^k) u ∧ lower (2*2^k) u < _))
      rw [hn, ht]
      omega
  · rw [if_neg h, if_neg h]
    omega

/-- The remaining reply enforces the selected literal. Here r is the number
    of shared high bits at and above S; the lemma is for a score below S. -/
theorem universal_close (k r seed x : Nat) (hseed : seed < 2^k) (hx : x < 2^(k+2)) :
    let F := 2^k
    let T := 2*F
    let y := upper (cap (k+2) r seed) x
    let pos := lower (cap (k+2) r T) y
    let neg := lower (cap (k+2) r F) y
    (x < T → pos = 0) ∧ (T ≤ x ∧ x < T+F → seed ≤ pos ∧ pos < F) ∧
    (x < F → neg = 0) ∧ (F ≤ x ∧ x < T → seed ≤ neg ∧ neg < F) := by
  dsimp only
  have hf := Nat.two_pow_pos k
  have h1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
  have h2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ, h1]; omega
  have hfull : x < 2^(k+2+r) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  rw [capped_round _ _ _ _ _ (by omega) (by omega) hfull,
      capped_round _ _ _ _ _ (by omega) (by omega) hfull, if_pos hx, if_pos hx, ← h1]
  rw [split_band (k+1) seed x (by omega) (by omega)]
  have seed_le (z : Nat) : seed ≤ upper seed z := by
    have h := upper_mono seed 0 z (Nat.zero_le _)
    rwa [upper_zero] at h
  refine ⟨fun hl => if_pos hl, ?_, ?_, ?_⟩
  · intro ⟨hl,hu⟩
    rw [if_neg (by omega)]
    exact ⟨seed_le _, upper_fits k seed _ hseed (by omega)⟩
  · intro hl
    rw [split_band k seed x hseed (by omega), if_pos hl]
  · intro ⟨hl,hu⟩
    rw [split_band k seed x hseed (by omega), if_neg (by omega)]
    exact ⟨seed_le _, upper_fits k seed _ hseed (by omega)⟩


/-- Repartition the same integer mask at the next lower binary digit. -/
theorem cap_next (k r low : Nat) :
    cap (k+1) r (2^k+low) = cap k (r+1) low := by
  have c := cap_base (k+1) r
  have e := cap_base k (r+1)
  have hex : k+1+r = k+(r+1) := by omega
  rw [hex] at c
  unfold cap block
  rw [Nat.pow_succ] at c ⊢
  omega

/-- Closing before opening in a universal suit makes its subsequent opening
    fatal, even if arbitrary intervening rounds further decrease the score. -/
theorem close_first_loses (k r seed x replyBit : Nat)
    (hs : seed < 2^k) (hr : replyBit = 2^k ∨ replyBit = 2*2^k)
    (hx : x < 2^(k+3+r)) :
    let S := 4*2^k
    let afterClose := lower (cap (k+3) r (S+replyBit))
      (upper (cap (k+2) (r+1) seed) x)
    ∀ z ≤ afterClose,
      let y := upper (cap (k+3) r (2*2^k+2^k)) z
      lower (cap (k+3) r (S+2^k)) y = 0 ∧
      lower (cap (k+3) r (S+2*2^k)) y = 0 := by
  dsimp only
  have hf := Nat.two_pow_pos k
  have h1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ, h1]; omega
  have h3 : k+2+(r+1) = k+3+r := by omega
  have hg : 4*2^k ≤ 2^(k+3+r) := by
    rw [← h2]
    apply Nat.pow_le_pow_right (by decide) (by omega)
  rw [← h2, cap_next (k+2) r replyBit]
  rw [capped_round (k+2) (r+1) seed replyBit x (by omega) (by omega) (by rwa [h3])]
  intro z hz
  have hzS : z < 4*2^k := by
    split at hz
    · have hm := matching_reply seed replyBit x (by omega)
      omega
    · omega
  have hu := (universal_open k r z (by omega)).1 hzS
  simpa only [h2] using hu

end VariableGates

/-! ## Formula -/

namespace GardenFormula
open XorBounds VariableGates SuitedGame

/-- Variable zero is the innermost variable. Higher levels are quantified earlier. -/
def K (i : Nat) := 2^(3*i)
def F (i : Nat) := 2^(3*i+1)
def T (i : Nat) := 2*F i
def S (i : Nat) := 4*F i
def width (n : Nat) := 3*n+1

theorem scale (i : Nat) : 0 < K i ∧ F i = 2*K i ∧ T i = 2*F i ∧ S i = 4*F i := by
  simp [K, F, T, S, Nat.pow_succ, Nat.mul_comm]
  exact Nat.two_pow_pos _

theorem level_lt {i j : Nat} (h : i < j) : S i ≤ K j := by
  have h' : 2^(3*i+3) ≤ 2^(3*j) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.pow_succ] at h'
  dsimp [S, F, K]
  rw [Nat.pow_succ]
  omega

inductive Act where
  | ex (i : Nat)
  | opening (i : Nat)
  | closing (i : Nat)
  | clause (c : Nat)
deriving DecidableEq, Repr

def Act.suit : Act → Nat
  | .ex i | .opening i | .closing i => 2*i
  | .clause c => 2*c+1

def reply (u : Nat → Bool) : Act → Act
  | .opening i => if u i then .opening i else .closing i
  | .closing i => if u i then .closing i else .opening i
  | a => a

theorem reply_suit (u) (a : Act) : (reply u a).suit = a.suit := by
  cases a with
  | ex | clause => rfl
  | opening i => cases h : u i <;> simp [reply, h, Act.suit]
  | closing i => cases h : u i <;> simp [reply, h, Act.suit]

def expLit (i : Nat) (b : Bool) := if b then 3*i+2 else 3*i+1

structure Instance where
  n : Nat
  c : Nat
  univ : Nat → Bool
  /-- At most one polarity of each variable per clause (tautologies are discarded). -/
  literal : Nat → Nat → Option Bool

/-- The bits of the mask are specified directly by the literals.
    The recursion explicitly constructs a binary word of the requested width. -/
def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (if f k then 2^k else 0) + bits f k

theorem bits_lt (f) (k) : bits f k < 2^k := by
  induction k with
  | zero => simp [bits]
  | succ k ih => simp only [bits, Nat.pow_succ]; split <;> omega

theorem bits_spec (f) (k j) : (bits f k).testBit j = (decide (j<k) && f j) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    by_cases he : j = k
    · subst j
      simp only [bits, Nat.lt_succ_self, decide_true, Bool.true_and]
      cases h : f k <;> simp [h, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (bits_lt f k)]
    · by_cases hj : j < k
      · have hl : j < k+1 := by omega
        simp only [bits, hl, decide_true, Bool.true_and]
        split
        · rw [Nat.testBit_two_pow_add_gt hj, ih]
          simp [hj]
        · simp [ih, hj]
      · have hl : k+1 ≤ j := by omega
        have hb : bits f (k+1) < 2^j :=
          Nat.lt_of_lt_of_le (bits_lt _ _) (Nat.pow_le_pow_right (by decide) hl)
        simp [Nat.testBit_lt_two_pow hb, Nat.not_lt_of_ge hl]

def allowed (I : Instance) (c j : Nat) : Bool :=
  (decide (j%3 = 1) && decide (I.literal c (j/3) = some false)) ||
  (decide (j%3 = 2) && decide (I.literal c (j/3) = some true))

def clauseMask (I : Instance) (c : Nat) := bits (fun j => !allowed I c j) (width I.n)

theorem allowed_literal (I : Instance) (c i) (b : Bool) :
    allowed I c (expLit i b) = decide (I.literal c i = some b) := by
  have ha : (3*i+1)/3=i := by omega
  have hb : (3*i+2)/3=i := by omega
  cases b <;> simp [allowed, expLit, ha, hb, Nat.mul_add_mod]

def masks (I : Instance) (attacking : Bool) : Act → Nat
  | .clause c => clauseMask I c
  | .ex i => cap (3*i+3) (width I.n-(3*i+3)) (if attacking then K i else T i)
  | .opening i => if attacking then cap (3*i+4) (width I.n-(3*i+4)) (T i+F i)
      else cap (3*i+3) (width I.n-(3*i+3)) (F i)
  | .closing i => cap (3*i+3) (width I.n-(3*i+3)) (if attacking then K i else T i)

def update (I : Instance) (a b : Act) (x : Nat) :=
  lower (masks I false b) (upper (masks I true a) x)

def Valid (I : Instance) : Act → Prop
  | .clause c => c < I.c
  | .ex i => i < I.n ∧ I.univ i = false
  | .opening i | .closing i => i < I.n ∧ I.univ i = true

def band (i : Nat) (b : Bool) (y : Nat) : Prop :=
  if b then T i ≤ y ∧ y < T i+F i else F i ≤ y ∧ y < T i

theorem high_bit (y : Nat) (h : 0 < y) : y.testBit y.log2 = true := by
  have hl := (Nat.le_log2 (by omega : y ≠ 0)).1 (Nat.le_refl y.log2)
  have hu := Nat.lt_log2_self (n := y)
  let z := y - 2^y.log2
  have hz : z < 2^y.log2 := by dsimp [z]; rw [Nat.pow_succ] at hu; omega
  have he : 2^y.log2+z=y := by dsimp [z]; omega
  simpa only [he, Nat.testBit_lt_two_pow hz, Bool.not_false] using Nat.testBit_two_pow_add_eq z y.log2

theorem clause_witness (I : Instance) (c x : Nat) (hx : x < 2^(width I.n))
    (hy : 0 < update I (.clause c) (.clause c) x) :
    ∃ i b, i < I.n ∧ I.literal c i = some b ∧ band i b (update I (.clause c) (.clause c) x) := by
  let y := update I (.clause c) (.clause c) x
  have cf := clause_floor (clauseMask I c) x
  change y ≤ x ∧ y &&& clauseMask I c = 0 ∧ _ at cf
  change 0 < y at hy
  have hw := (Nat.log2_lt (by omega : y ≠ 0)).2 (show y < 2^(width I.n) by omega)
  have dis (j : Nat) (hj : j < width I.n) (bit : y.testBit j = true) : allowed I c j = true := by
    have h := congrArg (fun v : Nat => v.testBit j) cf.2.1
    simpa [clauseMask, Nat.testBit_and, bits_spec, hj, bit] using h
  have ha := dis _ hw (high_bit y hy)
  have hl := (Nat.le_log2 (by omega : y ≠ 0)).1 (Nat.le_refl y.log2)
  have hu := Nat.lt_log2_self (n := y)
  let i := y.log2 / 3
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨hm, lit⟩ | ⟨hm, lit⟩
  · have he : y.log2 = 3*i+1 := by dsimp [i]; omega
    have hi : i < I.n := by dsimp [width] at hw; omega
    refine ⟨i, false, hi, lit, ?_⟩
    rw [he] at hl hu
    simpa [band, F, T, Nat.pow_succ, Nat.mul_comm] using And.intro hl hu
  · have he : y.log2 = 3*i+2 := by dsimp [i]; omega
    have hi : i < I.n := by dsimp [width] at hw; omega
    have hF : y.testBit (3*i+1) = false := by
      cases hb : y.testBit (3*i+1) with
      | false => rfl
      | true =>
        have hd := dis _ (by omega) hb
        change allowed I c (expLit i false) = true at hd
        rw [allowed_literal] at hd
        simp [show I.literal c i = some true from lit] at hd
    have eqT : 2^y.log2 = T i := by rw [he]; simp [T,F,Nat.pow_succ,Nat.mul_comm]
    rw [Nat.pow_succ, eqT] at hu
    rw [eqT] at hl
    have hf := Nat.two_pow_pos (3*i+1)
    have yy : y / 2^(3*i+1) < 4 := (Nat.div_lt_iff_lt_mul hf).2 (by dsimp [T,F] at hu; omega)
    have even : y / 2^(3*i+1) % 2 = 0 := by
      simp [bit_div_mod] at hF
      omega
    have bound : y / 2^(3*i+1) < 3 := by omega
    have hy' := (Nat.div_lt_iff_lt_mul hf).1 bound
    exact ⟨i, true, hi,lit, hl, by dsimp [T,F]; omega⟩

end GardenFormula

/-! ## Levels -/

namespace GardenFormula
open XorBounds VariableGates

theorem T_pow (i) : T i = 2^(3*i+2) := by simp [T,F,Nat.pow_succ,Nat.mul_comm]
theorem S_pow (i) : S i = 2^(3*i+3) := by rw [Nat.pow_succ, ← T_pow]; simp [T,S]; omega

private theorem levels {I : Instance} {i : Nat} (hi : i<I.n) :
    3*i+3+(width I.n-(3*i+3)) = width I.n ∧
    3*i+4+(width I.n-(3*i+4)) = width I.n ∧
    width I.n-(3*i+3) = width I.n-(3*i+4)+1 := by dsimp [width]; omega

theorem existential_step (I : Instance) (hi : i<I.n) (hx : x<2^(width I.n)) :
    update I (.ex i) (.ex i) x =
      if x<T i then 0 else if x<S i then upper (K i) (x-T i) else T i-1 := by
  have sc := scale i
  have H := existential_gate (3*i+2) (width I.n-(3*i+3)) (K i) x
    (by rw [← T_pow]; omega) (by rwa [(levels hi).1])
  simpa only [update, masks, T_pow, S_pow, if_true, Bool.false_eq_true, if_false] using H

private theorem resp_mask (I : Instance) (hi : i<I.n) (b : Bool) :
    cap (3*i+3) (width I.n-(3*i+3)) (if b then F i else T i) =
    cap (3*i+4) (width I.n-(3*i+4)) (S i + (if b then F i else T i)) := by
  rw [(levels hi).2.2, S_pow, cap_next]

theorem open_step (I : Instance) (u : Nat → Bool) (hi : i<I.n) (hx : x<2^(width I.n)) :
    let y := update I (.opening i) (reply u (.opening i)) x
    (x<S i → y=0) ∧ (S i≤x → band i (u i) y) := by
  have h := universal_open (3*i+1) (width I.n-(3*i+4)) x (by rwa [(levels hi).2.1])
  dsimp only at h
  cases hb : u i
  · have hm := resp_mask I hi false
    simp only [Bool.false_eq_true, if_false] at hm
    simp only [reply,hb,Bool.false_eq_true,if_false,update,masks,if_true,band,hm]
    exact ⟨fun h' => (h.1 h').2, fun h' => (h.2 h').2⟩
  · have hm := resp_mask I hi true
    simp only [if_true] at hm
    simp only [reply,hb,if_true,update,masks,band,hm]
    exact ⟨fun h' => (h.1 h').1, fun h' => (h.2 h').1⟩

theorem close_step (I : Instance) (u : Nat → Bool) (_hi : i<I.n) (hx : x<S i) :
    let y := update I (.closing i) (reply u (.closing i)) x
    (x < (if u i then T i else F i) → y=0) ∧
    (band i (u i) x → K i ≤ y ∧ y<F i) := by
  have sc := scale i
  have h := universal_close (3*i+1) (width I.n-(3*i+3)) (K i) x (by change K i < F i; omega)
    (by rwa [← S_pow])
  dsimp only at h
  cases hb : u i
  · simp only [reply,hb,Bool.false_eq_true,if_false,update,masks,if_true,band]
    exact ⟨h.2.2.1, h.2.2.2⟩
  · simp only [reply,hb,if_true,update,masks,Bool.false_eq_true,if_false,band]
    exact ⟨h.1, h.2.1⟩

theorem close_below (I : Instance) (u : Nat → Bool) (hi : i<I.n) (hx : x<2^(width I.n)) :
    update I (.closing i) (reply u (.closing i)) x < S i := by
  have sc := scale i
  have h (p : Nat) (hp : p=F i ∨ p=T i) :
      lower (cap (3*i+3) (width I.n-(3*i+3)) p)
      (upper (cap (3*i+3) (width I.n-(3*i+3)) (K i)) x) < S i := by
    rw [capped_round _ _ _ _ _ (by rw [← S_pow]; omega)
      (by rw [← S_pow]; omega) (by rwa [(levels hi).1])]
    split
    next hlt =>
      rw [← S_pow] at hlt
      exact Nat.lt_of_le_of_lt (matching_reply _ _ x (by omega)) hlt
    next => rw [← S_pow]; omega
  cases hb : u i <;> simp only [reply,hb,if_true,if_false,Bool.false_eq_true,update,masks]
  · exact h _ (Or.inl rfl)
  · exact h _ (Or.inr rfl)

theorem open_below (I : Instance) (u : Nat → Bool) (hi : i<I.n) (hx : x<2^(width I.n)) :
    update I (.opening i) (reply u (.opening i)) x < S i := by
  have h := open_step I u hi hx
  have sc := scale i
  by_cases hs : x<S i
  · rw [h.1 hs]; omega
  · have hb := h.2 (by omega)
    unfold band at hb
    split at hb <;> omega

theorem ex_constraints (I : Instance) (hi : i<I.n) (hx : x<2^(width I.n))
    (hp : 0 < update I (.ex i) (.ex i) x) :
    let y := update I (.ex i) (.ex i) x
    T i ≤ x ∧ y<T i ∧ (x<T i+F i → y<F i) := by
  have sc := scale i
  have eq := existential_step I hi hx
  dsimp only
  split at eq
  · omega
  · split at eq
    · have hfit := upper_fits (3*i+2) (K i) (x-T i) (by rw [← T_pow]; omega)
        (by rw [← T_pow]; omega)
      rw [← T_pow] at hfit
      refine ⟨by omega,by omega,fun h => ?_⟩
      have f := upper_fits (3*i+1) (K i) (x-T i) (by change K i < F i; omega)
        (by change x-T i < F i; omega)
      change upper (K i) (x-T i) < F i at f
      omega
    · omega

theorem decreasing (I : Instance) (u : Nat → Bool) (a : Act) (hv : Valid I a) (x : Nat) :
    update I a (reply u a) x ≤ x := by
  apply matching_reply
  cases a with
  | clause => exact Nat.le_refl _
  | ex i =>
    have sc := scale i
    dsimp [reply,masks,cap,block]; omega
  | closing i =>
    have sc := scale i
    cases he : u i <;> simp [reply,he,masks,cap,block] <;> omega
  | opening i =>
    have sc := scale i
    have hp := hv.1
    cases he : u i
    · have hm := resp_mask I hp false
      simp only [Bool.false_eq_true,if_false] at hm
      simp only [reply,he,Bool.false_eq_true,if_false,masks,if_true]
      rw [hm]; unfold cap block; omega
    · have hm := resp_mask I hp true
      simp only [if_true] at hm
      simp only [reply,he,if_true,masks,Bool.false_eq_true,if_false]
      rw [hm]; unfold cap block; omega

end GardenFormula

/-! ## Strategy -/

namespace GardenFormula
open XorBounds SuitedGame

def varCards (I : Instance) (i : Nat) : List Act :=
  if I.univ i then [.opening i, .closing i] else [.ex i]

def cards (I : Instance) := (List.range I.n).flatMap (varCards I) ++ (List.range I.c).map Act.clause

theorem card_valid (I : Instance) (a : Act) : a ∈ cards I ↔ Valid I a := by
  have entry (j : Nat) : ∀ {a}, a ∈ varCards I j ↔
      (I.univ j = true ∧ (a = .opening j ∨ a = .closing j)) ∨
      (I.univ j = false ∧ a = .ex j) := by
    intro a
    cases he : I.univ j <;> simp [varCards,he]
  cases a <;> simp [cards,entry,Valid] <;> grind

theorem reply_perm (I : Instance) (u : Nat → Bool) :
    ((cards I).map (reply u)).Perm (cards I) := by
  have hv (js : List Nat) : ((js.flatMap (varCards I)).map (reply u)).Perm (js.flatMap (varCards I)) := by
    induction js with
    | nil => exact .nil
    | cons j js ih =>
      simp only [List.flatMap_cons, List.map_append]
      apply List.Perm.append _ ih
      cases h : I.univ j <;> cases hb : u j <;> simp [varCards,h,reply,hb]
      exact List.Perm.swap _ _ _
  unfold cards
  rw [List.map_append]
  apply List.Perm.append (hv _)
  simp [List.map_map, Function.comp_def,reply]

theorem pick_perm {a : α} (h : Pick a xs ys) : xs.Perm (a::ys) := by
  induction h with
  | head => exact .refl _
  | tail b h ih => exact (ih.cons b).trans (.swap _ _ _)

theorem pick_erase [DecidableEq α] {a : α} (h : a ∈ xs) : Pick a xs (xs.erase a) := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases e : b = a
    · subst b; simpa using Pick.head (a:=a) bs
    · have ne : ¬(b == a) := by simpa using e
      rw [List.erase_cons_tail ne]
      exact .tail b (ih (by simpa [Ne.symm e] using h))

abbrev CardWin (I : Instance) := @Wins Act (fun a b => a.suit=b.suit) (update I)

inductive Tree where
  | tip
  | play (a : Act) (next : Act → Tree)

inductive Implements (I : Instance) : Tree → List Act → List Act → Nat → Prop where
  | done {x} : 0<x → Implements I .tip [] [] x
  | play {x a xs xs' ys next} : Pick a xs xs' →
      (∀ b, b ∈ ys → a.suit=b.suit → Implements I (next b) xs' (ys.erase b) (update I a b x)) →
      Implements I (.play a next) xs ys x

theorem strategy_tree (h : CardWin I xs ys x) : ∃ t, Implements I t xs ys x := by
  classical
  induction h with
  | done h => exact ⟨.tip,.done h⟩
  | @move a xs xs' ys x ha _ ih =>
    let eligible (b : Act) := b ∈ ys ∧ a.suit=b.suit
    have ex (b : Act) (hb : eligible b) := ih b _ (pick_erase hb.1) hb.2
    let next (b : Act) := if h : eligible b then Classical.choose (ex b h) else Tree.tip
    refine ⟨.play a next, .play ha ?_⟩
    intro b hb hs
    have he : eligible b := ⟨hb,hs⟩
    simpa only [next,dif_pos he] using Classical.choose_spec (ex b he)

structure Event where
  act : Act
  before : Nat
  after : Nat
deriving DecidableEq

def log (I : Instance) (u : Nat → Bool) : Tree → Nat → List Event
  | .tip, _ => []
  | .play a next, x =>
    let b := reply u a
    let y := update I a b x
    ⟨a,x,y⟩ :: log I u (next b) y

/-- A complete successful run, with the actual numerical value of each move. -/
inductive Run (I : Instance) (u : Nat → Bool) : Nat → List Act → List Event → Prop where
  | done {x} : 0<x → Run I u x [] []
  | play {x xs xs' a tail} : Pick a xs xs' → Valid I a →
      Run I u (update I a (reply u a) x) xs' tail →
      Run I u x xs (⟨a,x,update I a (reply u a) x⟩ :: tail)

theorem run_strategy (u) (h : Implements I t xs ys x)
    (perm : (xs.map (reply u)).Perm ys) (valid : ∀ a ∈ xs, Valid I a) : Run I u x xs (log I u t x) := by
  induction h with
  | done h => exact .done h
  | @play x a xs xs' ys next ha _ ih =>
    have pick := pick_perm ha
    have pm := ((pick.map (reply u)).symm.trans perm)
    have hb : reply u a ∈ ys := pm.mem_iff.1 (.head _)
    have pt := pm.trans (List.perm_cons_erase hb)
    apply Run.play ha (valid _ (pick.mem_iff.2 (.head _)))
    apply ih (reply u a) hb (reply_suit u a).symm (List.Perm.cons_inv pt)
    intro c hc
    exact valid _ (pick.mem_iff.2 (.tail _ hc))

theorem run_actions (h : Run I u x xs es) : (es.map Event.act).Perm xs := by
  induction h with
  | done => exact .nil
  | play ha _ _ ih => exact (ih.cons _).trans (pick_perm ha).symm

theorem run_positive (h : Run I u x xs es) : 0<x := by
  induction h with
  | done hz => exact hz
  | play _ hv _ ih => exact Nat.lt_of_lt_of_le ih (decreasing _ _ _ hv _)

theorem run_entry (h : Run I u x xs es) (he : e ∈ es) :
    Valid I e.act ∧ e.before ≤ x ∧ 0<e.after ∧ e.after ≤ e.before ∧
    e.after = update I e.act (reply u e.act) e.before := by
  induction h with
  | done => contradiction
  | @play z left rest a tail _ hv hr ih =>
    have hd := decreasing I u a hv z
    rcases List.mem_cons.1 he with rfl | ht
    · exact ⟨hv,Nat.le_refl _,run_positive hr,hd,rfl⟩
    · obtain ⟨v,b,p,m,d⟩ := ih ht
      exact ⟨v,by omega,p,m,d⟩

theorem run_order (h : Run I u x xs es) (ha : a∈es) (hb : b∈es) :
    a=b ∨ a.before≤b.after ∨ b.before≤a.after := by
  induction h with
  | done => contradiction
  | play _ _ hr ih =>
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (run_entry hr hb).2.1)
    · exact Or.inr (Or.inl (run_entry hr ha).2.1)
    · exact ih ha hb

end GardenFormula

/-! ## Soundness -/

namespace GardenFormula

def committed (es : List Event) (i : Nat) : Prop :=
  ∃ e ∈ es, e.act = .ex i ∧ e.after < F i

theorem committed_cons (e : Event) (es) (i) :
    committed (e::es) i ↔ (e.act = .ex i ∧ e.after < F i) ∨ committed es i := by
  simp [committed]

private theorem find_event (r : Run I u x (cards I) es) {a} (h : Valid I a) :
    ∃ e∈es, e.act=a := by
  have h' := (run_actions r).mem_iff.2 ((card_valid I a).2 h)
  exact List.mem_map.1 h'

private theorem compare_events (r : Run I u x xs es) (he : e∈es) (hf : f∈es) (ne : e.act≠f.act) :
    e.before ≤ f.after ∨ f.before ≤ e.after := by
  rcases run_order r he hf with h|h
  · exact False.elim (ne (congrArg Event.act h))
  · exact h

private theorem ex_at (r : Run I u x xs es) (hx : x<2^(width I.n)) (he : e∈es) (ha : e.act=.ex i) :
    T i≤e.before ∧ e.after<T i ∧ (e.before<T i+F i → e.after<F i) := by
  obtain ⟨hv,hx',hp,_,eq⟩ := run_entry r he
  rw [ha] at hv eq
  change e.after = update I (.ex i) (.ex i) e.before at eq
  rw [eq] at hp ⊢
  exact ex_constraints I hv.1 (by omega) hp

theorem existential_witness (r : Run I u x (cards I) es) (hx : x<2^(width I.n))
    (hi : i<I.n) (kind : I.univ i=false) (hw : w∈es) (hc : w.act=.clause c)
    (bw : band i b w.after) : committed es i ↔ b=true := by
  have wle := (run_entry r hw).2.2.2.1
  have facts (e) (he : e∈es) (ha : e.act=.ex i) :
      (e.before ≤ w.after ∨ w.before ≤ e.after) ∧
      T i≤e.before ∧ e.after<T i ∧ (e.before<T i+F i → e.after<F i) :=
    ⟨compare_events r he hw (by simp [ha,hc]),ex_at r hx he ha⟩
  cases b with
  | false =>
    simp only [band,Bool.false_eq_true,if_false] at bw
    simp only [Bool.false_eq_true,iff_false]
    rintro ⟨e,he,ha,hlo⟩
    have hf := facts e he ha
    omega
  | true =>
    obtain ⟨e,he,ha⟩ := find_event r (a:=.ex i) ⟨hi,kind⟩
    simp only [band,if_true] at bw
    have hf := facts e he ha
    exact ⟨fun _ => rfl, fun _ => ⟨e,he,ha,hf.2.2.2 (by omega)⟩⟩

private theorem op_at (r : Run I u x xs es) (hx : x<2^(width I.n)) (he : e∈es) (ha : e.act=.opening i) :
    S i≤e.before ∧ band i (u i) e.after := by
  obtain ⟨hv,hx',hp,_,eq⟩ := run_entry r he
  rw [ha] at hv eq
  have h := open_step I u hv.1 (by omega : e.before < 2^(width I.n))
  dsimp only at h
  rw [← eq] at h
  have hh : S i≤e.before := by have hn := h.1; omega
  exact ⟨hh,h.2 hh⟩

theorem universal_witness (r : Run I u x (cards I) es) (hx : x<2^(width I.n))
    (hi : i<I.n) (kind : I.univ i=true) (hw : w∈es) (hc : w.act=.clause c)
    (bw : band i b w.after) : u i = b := by
  obtain ⟨o,ho,ao⟩ := find_event r (a:=.opening i) ⟨hi,kind⟩
  obtain ⟨g,hg,ag⟩ := find_event r (a:=.closing i) ⟨hi,kind⟩
  obtain ⟨_,hgb,hgp,hgl,eq⟩ := run_entry r hg
  rw [ag] at eq
  have gu := close_below I u hi (by omega : g.before<2^(width I.n))
  rw [← eq] at gu
  obtain ⟨olo,ob⟩ := op_at r hx ho ao
  have order := compare_events r ho hg (by simp [ao,ag])
  have afterO : g.before ≤ o.after := by omega
  have ow := compare_events r ho hw (by simp [ao,hc])
  have gw := compare_events r hg hw (by simp [ag,hc])
  have wl := (run_entry r hw).2.2.2.1
  have sc := scale i
  cases hv : u i <;> cases b
  · rfl
  · simp only [hv,band,if_true,Bool.false_eq_true,if_false] at ob bw
    omega
  · simp only [hv,band,if_true,Bool.false_eq_true,if_false] at ob bw
    have cl := close_step I u hi (by omega : g.before < S i)
    dsimp only at cl
    rw [← eq] at cl
    simp only [hv,band,if_true] at cl
    have ge : T i≤g.before := by have hn := cl.1; omega
    have gf := (cl.2 ⟨ge,by omega⟩).2
    omega
  · rfl

theorem no_future_gate (r : Run I u x xs es) (hx : x<2^(width I.n)) (lo : x<T i) :
    ¬ committed es i := by
  rintro ⟨e,he,ha,_⟩
  have hb := (run_entry r he).2.1
  have hm := (ex_at r hx he ha).1
  omega

/-- Compare two plays of the very same strategy against different universal assignments. -/
theorem online (I : Instance) (i : Nat) (kind : I.univ i=false) (u v : Nat → Bool)
    (past : ∀ j, i<j → I.univ j=true → u j=v j)
    (t : Tree) (x : Nat) (hx : x<2^(width I.n))
    (ru : Run I u x xu (log I u t x)) (rv : Run I v x xv (log I v t x)) :
    committed (log I u t x) i ↔ committed (log I v t x) i := by
  induction t generalizing x xu xv with
  | tip => rfl
  | play a next ih =>
    cases ru with
    | play hu vu tailu =>
      cases rv with
      | play hh vv tailv =>
        have du := decreasing I u a vu x
        have dv := decreasing I v a vv x
        simp only [log,committed_cons]
        by_cases same : reply u a=reply v a
        · rw [same] at tailu ⊢
          exact or_congr Iff.rfl (ih _ _ (by omega) tailu tailv)
        · have cut (j) (valid : j<I.n ∧ I.univ j=true) (ne : u j≠v j) : S j ≤ K i := by
            have h : j<i := by
              by_cases h : i<j
              · exact False.elim (ne (past j h valid.2))
              · have diff : j≠i := by intro e; rw [e,kind] at valid; exact Bool.noConfusion valid.2
                omega
            exact level_lt h
          have sc := scale i
          have facts : a≠.ex i ∧ update I a (reply u a) x<T i ∧ update I a (reply v a) x<T i := by
            cases a with
            | ex | clause => exact False.elim (same rfl)
            | opening j =>
              have ne : u j≠v j := by intro e; apply same; simp only [reply,e]
              have low := cut j vu ne
              have h1 := open_below I u vu.1 hx
              have h2 := open_below I v vu.1 hx
              exact ⟨by simp,by omega,by omega⟩
            | closing j =>
              have ne : u j≠v j := by intro e; apply same; simp only [reply,e]
              have low := cut j vu ne
              have h1 := close_below I u vu.1 hx
              have h2 := close_below I v vu.1 hx
              exact ⟨by simp,by omega,by omega⟩
          simp only [facts.1,false_and,false_or]
          exact iff_of_false (no_future_gate tailu (by omega) facts.2.1)
            (no_future_gate tailv (by omega) facts.2.2)

end GardenFormula

/-! ## Truth -/

namespace GardenFormula

def matrix (I : Instance) (v : Nat → Bool) :=
  ∀ c, c<I.c → ∃ i, i<I.n ∧ I.literal c i = some (v i)

def put (v : Nat → Bool) (i : Nat) (b : Bool) (j : Nat) := if j=i then b else v j

def eval (I : Instance) : Nat → (Nat → Bool) → Prop
  | 0, v => matrix I v
  | k+1, v => if I.univ k then ∀ b, eval I k (put v k b) else ∃ b, eval I k (put v k b)

def TrueQBF (I : Instance) := eval I I.n (fun _ => false)

/-- A family of satisfying assignments that reads only the previous universal answers
    gives truth in the ordinary recursively alternating QBF semantics. -/
theorem eval_of_online (I : Instance) (s : (Nat → Bool) → Nat → Bool)
    (hu : ∀ u i, I.univ i=true → s u i=u i)
    (he : ∀ u v i, I.univ i=false → (∀ j, i<j → I.univ j=true → u j=v j) → s u i=s v i)
    (hm : ∀ u, matrix I (s u)) : TrueQBF I := by
  have partialEval (k : Nat) (hk : k ≤ I.n) (v u : Nat → Bool)
      (h : ∀ j, k ≤ j → j<I.n → v j=s u j) : eval I k v := by
    induction k generalizing v u with
    | zero =>
      intro c hc
      obtain ⟨i,hi,lit⟩ := hm u c hc
      exact ⟨i,hi,by rwa [h i (Nat.zero_le _) hi]⟩
    | succ k ih =>
      simp only [eval]
      split
      next kind =>
        intro b
        let u' := put u k b
        apply ih (by omega) _ u'
        intro j hj hn
        by_cases eq : j=k
        · subst j; simp [put,hu _ _ kind,u']
        · rw [put,if_neg eq,h j (by omega) hn]
          cases kindj : I.univ j
          · apply he _ _ _ kindj
            intro l hl _
            simp [u',put,show l≠k by omega]
          · simp [hu _ _ kindj,u',put,eq]
      next kind =>
        refine ⟨s u k, ih (by omega) _ u ?_⟩
        intro j hj hn
        by_cases eq : j=k
        · simp [put,eq]
        · simp [put,eq,h j (by omega) hn]
  exact partialEval I.n (Nat.le_refl _) _ (fun _ => false) (by intros; omega)

theorem win_implies_true (I : Instance) (x : Nat) (hx : x<2^(width I.n))
    (win : CardWin I (cards I) (cards I) x) : TrueQBF I := by
  classical
  obtain ⟨tree,impl⟩ := strategy_tree win
  have run (u : Nat → Bool) := run_strategy u impl (reply_perm I u) (fun a h => (card_valid I a).1 h)
  let s (u : Nat → Bool) (i : Nat) : Bool :=
    if I.univ i then u i else decide (committed (log I u tree x) i)
  apply eval_of_online I s
  · intro u i h; simp [s,h]
  · intro u v i hk hp
    simp only [s,hk,Bool.false_eq_true,if_false]
    rw [propext (online I i hk u v hp tree x hx (run u) (run v))]
  · intro u c hc
    have h := run u
    have hmem := (run_actions h).mem_iff.2 ((card_valid I (.clause c)).2 hc)
    obtain ⟨w,hw,ha⟩ := List.mem_map.1 hmem
    obtain ⟨_,pre,pos,_,eq⟩ := run_entry h hw
    rw [ha] at eq
    change w.after = update I (.clause c) (.clause c) w.before at eq
    rw [eq] at pos
    obtain ⟨i,b,hi,lit,bw⟩ := clause_witness I c w.before (by omega) pos
    rw [← eq] at bw
    refine ⟨i,hi,?_⟩
    have hs : s u i=b := by
      cases hk : I.univ i
      · have com := existential_witness h hx hi hk hw ha bw
        cases b <;> simp_all [s]
      · simpa [s,hk] using universal_witness h hx hi hk hw ha bw
    rwa [hs]

end GardenFormula

/-! ## Construction -/

namespace GardenFormula
open XorBounds SuitedGame

theorem wins_perm {α : Type} [DecidableEq α] {allow : α → α → Prop} {round : α → α → Nat → Nat}
    {xs ys as' bs : List α} {x : Nat} (hw : Wins allow round xs ys x) (pa : xs.Perm as') (pb : ys.Perm bs) : Wins allow round as' bs x := by
  induction hw generalizing as' bs with
  | done h =>
    have ea := pa.length_eq
    have eb := pb.length_eq
    cases as' <;> cases bs <;> simp_all
    exact .done h
  | @move a xs tail ys x pick _ ih =>
    have pp := pick_perm pick
    have mem := pa.mem_iff.1 (pp.mem_iff.2 (List.Mem.head _))
    have rest := (pp.symm.trans (pa.trans (List.perm_cons_erase mem))).cons_inv
    apply Wins.move (pick_erase mem)
    intro b br picked allowed
    have bp := pick_perm picked
    have bm := pb.mem_iff.2 (bp.mem_iff.2 (List.Mem.head _))
    exact ih b _ (pick_erase bm) allowed rest
      (((List.perm_cons_erase bm).symm.trans (pb.trans bp)).cons_inv)

theorem fixed_round (I : Instance) (a b : Act) (as' bs : List Act) (x)
    (only : ∀ t∈b::bs, a.suit=t.suit → t=b)
    (hw : CardWin I as' bs (update I a b x)) : CardWin I (a::as') (b::bs) x := by
  apply Wins.move (Pick.head _)
  intro t ts hp hs
  have pm := pick_perm hp
  have eq := only t (pm.mem_iff.2 (.head _)) hs
  subst t
  exact wins_perm hw (.refl _) pm.cons_inv

private theorem clause_only {t : Act} (hs : (Act.clause c).suit = t.suit) : t=.clause c := by
  cases t <;> simp [Act.suit] at * <;> omega

def value (i : Nat) (b : Bool) := if b then T i else F i

theorem literal_fixed (I : Instance) {i c : Nat} (hi : i<I.n) (h : I.literal c i=some b) :
    value i b &&& clauseMask I c = 0 := by
  have e : value i b = 2^(expLit i b) := by cases b <;> simp [value,T_pow,F,expLit]
  have small : expLit i b < width I.n := by cases b <;> dsimp [expLit,width] <;> omega
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases eq : expLit i b=j
  · subst j; simp [e,Nat.testBit_and,clauseMask,bits_spec,small,allowed_literal,h]
  · simp [e,Nat.testBit_two_pow,eq,Nat.testBit_and]

theorem serve (I : Instance) (hi : i<I.n) (cs : List Nat) (as' bs : List Act) (b : Bool)
    (lit : ∀ c∈cs, I.literal c i = some b)
    (cont : ∀ z, value i b ≤ z → z<2^(width I.n) → CardWin I as' bs z)
    (x) (lo : value i b ≤ x) (hiw : x<2^(width I.n)) :
    CardWin I (cs.map Act.clause ++ as') (cs.map Act.clause ++ bs) x := by
  induction cs generalizing x with
  | nil => exact cont x lo hiw
  | cons c cs ih =>
    apply fixed_round
    · intro t _ hs; exact clause_only hs
    · have cf := clause_floor (clauseMask I c) x
      exact ih (fun j hj => lit j (.tail _ hj)) _
        (cf.2.2 _ lo (literal_fixed I hi (lit c (.head _)))) (Nat.lt_of_le_of_lt cf.1 hiw)

theorem entry_scale (i : Nat) : K (i+1)=S i := by
  rw [S_pow]; rfl

theorem ex_pass (I : Instance) (hi : i<I.n) (hx : x<2^(width I.n)) (ht : T i≤x) :
    K i ≤ update I (.ex i) (.ex i) x := by
  have sc := scale i
  rw [existential_step I hi hx,if_neg (by omega)]
  split
  · have h := upper_mono (K i) 0 (x-T i) (Nat.zero_le _)
    rwa [upper_zero] at h
  · omega

theorem ex_negative (I : Instance) (hi : i<I.n) (hx : x<2^(width I.n)) (ht : S i≤x) :
    F i ≤ update I (.ex i) (.ex i) x := by
  have sc := scale i
  rw [existential_step I hi hx,if_neg (by omega),if_neg (by omega)]
  omega

def vars (I : Instance) (k : Nat) := (List.range k).flatMap (varCards I)

theorem old_suit (I : Instance) {a : Act} (h : a∈vars I k) : a.suit ≠ 2*k := by
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.1 h
  have lt := List.mem_range.1 hj
  cases q : I.univ j with
  | false => simp [varCards,q] at hm; subst a; simp [Act.suit]; omega
  | true => simp [varCards,q] at hm; rcases hm with ha|ha <;> subst a <;> simp [Act.suit] <;> omega

theorem clause_suit_odd (c i : Nat) : (Act.clause c).suit ≠ 2*i := by simp [Act.suit]; omega

def selected (I : Instance) (i : Nat) (b : Bool) (cs : List Nat) :=
  cs.filter (fun c => decide (I.literal c i=some b))

def remaining (I : Instance) (i : Nat) (b : Bool) (cs : List Nat) :=
  cs.filter (fun c => !decide (I.literal c i=some b))

theorem split_clauses (I : Instance) (i : Nat) (b : Bool) (cs : List Nat) :
    (cs.map Act.clause).Perm ((selected I i b cs).map Act.clause ++ (remaining I i b cs).map Act.clause) := by
  rw [← List.map_append]
  apply List.Perm.map
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    by_cases h : I.literal c i = some b
    · simpa [selected,remaining,h] using ih.cons c
    · simp only [selected,remaining,List.filter_cons, h,decide_false,Bool.not_false,Bool.false_eq_true,if_false,if_true]
      exact (ih.cons c).trans List.perm_middle.symm

end GardenFormula

/-! ## Completeness -/

namespace GardenFormula
open SuitedGame XorBounds

def hand (I : Instance) (k : Nat) (cs : List Nat) := vars I k ++ cs.map Act.clause

theorem hand_next (I : Instance) (k) (cs : List Nat) :
    (varCards I k ++ hand I k cs).Perm (hand I (k+1) cs) := by
  simp only [hand,vars,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [← List.append_assoc]; exact List.perm_append_comm.append_right _

theorem hand_split (I : Instance) (k b) (cs : List Nat) :
    (hand I k cs).Perm ((selected I k b cs).map Act.clause ++ hand I k (remaining I k b cs)) := by
  have h := (split_clauses I k b cs).append_left (vars I k)
  apply h.trans
  exact List.perm_append_comm_assoc _ _ _

theorem fresh_hand (I : Instance) (k) (cs : List Nat) {a : Act} (ha : a ∈ hand I k cs) :
    a.suit≠2*k := by
  rcases List.mem_append.1 ha with h|h
  · exact old_suit I h
  · obtain ⟨c,_,rfl⟩ := List.mem_map.1 h
    exact clause_suit_odd _ _

private theorem forced (I : Instance) (a b : Act) {k : Nat} (cs : List Nat) (x : Nat)
    (ha : a.suit=2*k) (h : CardWin I (hand I k cs) (hand I k cs) (update I a b x)) :
    CardWin I (a::hand I k cs) (b::hand I k cs) x := by
  apply fixed_round _ _ _ _ _ _ _ h
  intro t ht hs
  rcases List.mem_cons.1 ht with rfl|hm
  · rfl
  · exact False.elim (fresh_hand I k cs hm (hs.symm.trans ha))

private theorem serve_before (I : Instance) {i : Nat} (hi : i<I.n) (b : Bool) (cs : List Nat)
    (a r : Act) (x) (hx : value i b ≤ x) (hw : x<2^(width I.n))
    (cont : ∀ z, value i b ≤ z → z ≤ x → z<2^(width I.n) →
      CardWin I (a::hand I i (remaining I i b cs)) (r::hand I i (remaining I i b cs)) z) :
    CardWin I (a::hand I i cs) (r::hand I i cs) x := by
  let front := (selected I i b cs).map Act.clause
  let rest := hand I i (remaining I i b cs)
  have reorder (s : Act) : (front ++ s::rest).Perm (s::hand I i cs) :=
    List.perm_middle.trans ((hand_split I i b cs).symm.cons s)
  have aux (js : List Nat) (lit : ∀ c∈js, I.literal c i=some b) (z : Nat)
      (zl : value i b ≤ z) (zu : z ≤ x) :
      CardWin I (js.map Act.clause ++ a::rest) (js.map Act.clause ++ r::rest) z := by
    induction js generalizing z with
    | nil => exact cont z zl zu (by omega)
    | cons c tail ih =>
      apply fixed_round
      · intro t _ hs; cases t <;> simp [Act.suit] at * <;> omega
      · have cf := clause_floor (clauseMask I c) z
        exact ih (fun j h => lit j (.tail _ h)) _
          (cf.2.2 _ zl (literal_fixed I hi (lit c (.head _)))) (by exact Nat.le_trans cf.1 zu)
  exact wins_perm (aux (selected I i b cs) (by simp [selected]) x hx (Nat.le_refl _)) (reorder a) (reorder r)

private theorem serve_after (I : Instance) {i : Nat} (hi : i<I.n) (b : Bool) (cs : List Nat)
    (x) (hx : value i b ≤ x) (hw : x<2^(width I.n))
    (cont : ∀ z, K i≤z → z<2^(width I.n) →
      CardWin I (hand I i (remaining I i b cs)) (hand I i (remaining I i b cs)) z) :
    CardWin I (hand I i cs) (hand I i cs) x := by
  have sc := scale i
  have hk : K i ≤ value i b := by cases b <;> dsimp [value] <;> omega
  exact wins_perm (serve I hi (selected I i b cs) _ _ b (by simp [selected])
    (fun z h => cont z (Nat.le_trans hk h)) x hx hw)
    (hand_split I i b cs).symm (hand_split I i b cs).symm

private theorem existential_stage (I : Instance) {i : Nat} (hi : i<I.n) (kind : I.univ i=false)
    (b : Bool) (cs : List Nat) (x) (lo : S i≤x) (hw : x<2^(width I.n))
    (cont : ∀ z, K i≤z → z<2^(width I.n) →
      CardWin I (hand I i (remaining I i b cs)) (hand I i (remaining I i b cs)) z) :
    CardWin I (.ex i::hand I i cs) (.ex i::hand I i cs) x := by
  have sc := scale i
  have dec (z : Nat) : update I (.ex i) (.ex i) z ≤ z := decreasing I (fun _ => false) (.ex i) ⟨hi,kind⟩ z
  cases b
  · apply forced I (.ex i) (.ex i) cs x rfl
    exact serve_after I hi false cs _ (ex_negative I hi hw lo)
      (Nat.lt_of_le_of_lt (dec x) hw) cont
  · apply serve_before I hi true cs (.ex i) (.ex i) x (by dsimp [value]; omega) hw
    intro z hz _ hbound
    apply forced I _ _ _ _ rfl
    exact cont _ (ex_pass I hi hbound hz) (Nat.lt_of_le_of_lt (dec z) hbound)

private theorem universal_stage (I : Instance) {i : Nat} (hi : i<I.n) (kind : I.univ i=true)
    (cs : List Nat) (x) (lo : S i≤x) (hw : x<2^(width I.n))
    (cont : ∀ b z, K i≤z → z<2^(width I.n) →
      CardWin I (hand I i (remaining I i b cs)) (hand I i (remaining I i b cs)) z) :
    CardWin I (.opening i::.closing i::hand I i cs) (.opening i::.closing i::hand I i cs) x := by
  have branch (b : Bool) :
      let u : Nat → Bool := fun _ => b
      CardWin I (.closing i :: hand I i cs) (reply u (.closing i) :: hand I i cs)
        (update I (.opening i) (reply u (.opening i)) x) := by
    let u : Nat → Bool := fun _ => b
    let y := update I (.opening i) (reply u (.opening i)) x
    have hb : band i b y := (open_step I u hi hw).2 lo
    have bound : y<2^(width I.n) := Nat.lt_of_le_of_lt (decreasing I u (.opening i) ⟨hi,kind⟩ x) hw
    have sc := scale i
    have lb : value i b ≤ y := by cases b <;> exact hb.1
    apply serve_before I hi b cs (.closing i) (reply u (.closing i)) y lb bound
    intro z hz zy zw
    have bz : band i b z := by
      cases b <;> dsimp [band,value] at * <;> omega
    have zs : z<S i := by cases b <;> dsimp [band] at bz <;> omega
    apply forced I _ _ _ _ rfl
    exact cont b _ ((close_step I u hi zs).2 bz).1
      (Nat.lt_of_le_of_lt (decreasing I u (.closing i) ⟨hi,kind⟩ z) zw)
  apply Wins.move (.head _)
  intro b bs hp hs
  have pm := pick_perm hp
  have mem := pm.mem_iff.2 (List.Mem.head _)
  rcases List.mem_cons.1 mem with rfl | hm
  · exact wins_perm (branch true) (.refl _) pm.cons_inv
  · rcases List.mem_cons.1 hm with rfl | ht
    · exact wins_perm (branch false) (.refl _) ((List.Perm.swap _ _ _).trans pm).cons_inv
    · exact False.elim (fresh_hand I i cs ht hs.symm)

theorem true_implies_win (I : Instance) (truth : TrueQBF I) :
    CardWin I (cards I) (cards I) (K I.n) := by
  have build (k : Nat) (hk : k≤I.n) (v : Nat → Bool) (ht : eval I k v)
      (cs : List Nat) (valid : ∀ c∈cs, c<I.c)
      (unsat : ∀ c∈cs, ∀ j, k≤j → j<I.n → I.literal c j ≠ some (v j))
      (x : Nat) (lo : K k≤x) (hiw : x<2^(width I.n)) : CardWin I (hand I k cs) (hand I k cs) x := by
    induction k generalizing v cs x with
    | zero =>
      have empty : cs=[] := by
        cases cs with
        | nil => rfl
        | cons c cs =>
          obtain ⟨j,hj,lit⟩ := ht c (valid c (.head _))
          exact False.elim (unsat c (.head _) j (Nat.zero_le _) hj lit)
      subst cs
      exact .done (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
    | succ i ih =>
      rw [entry_scale] at lo
      have nxt (b : Bool) (ev : eval I i (put v i b)) (z : Nat)
          (hl : K i≤z) (hb : z<2^(width I.n)) :
          CardWin I (hand I i (remaining I i b cs)) (hand I i (remaining I i b cs)) z := by
        apply ih (by omega) (put v i b) ev _ _ _ z hl hb
        · intro c hc; exact valid c (List.mem_filter.1 hc).1
        · intro c hc j hj jn
          obtain ⟨hmem,hmiss⟩ := List.mem_filter.1 hc
          by_cases hj' : j=i
          · subst j; simpa [put] using hmiss
          · simp [put,hj',unsat c hmem j (by omega) jn]
      apply wins_perm _ (hand_next I i cs) (hand_next I i cs)
      cases kind : I.univ i with
      | false =>
        simp only [eval,kind,Bool.false_eq_true,if_false] at ht
        obtain ⟨b,ev⟩ := ht
        simpa [varCards,kind] using existential_stage I (by omega : i<I.n) kind b cs x lo hiw (nxt b ev)
      | true =>
        simp only [eval,kind,if_true] at ht
        simpa [varCards,kind] using universal_stage I (by omega : i<I.n) kind cs x lo hiw (fun b => nxt b (ht b))
  apply build I.n (Nat.le_refl _) _ truth (List.range I.c) (by simp) (by intros; omega) _ (Nat.le_refl _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (by dsimp [width]; omega)

theorem true_iff_suited_win (I : Instance) :
    TrueQBF I ↔ CardWin I (cards I) (cards I) (K I.n) :=
  ⟨true_implies_win I,win_implies_true I _ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (by dsimp [width]; omega))⟩

end GardenFormula

/-! ## Encoding -/

namespace GardenFormula
open XorBounds VariableGates SuitedGame

theorem pick_map (f : α → β) {a : α} (p : Pick a xs ys) : Pick (f a) (xs.map f) (ys.map f) := by
  induction p with
  | head => exact .head _
  | tail b _ ih => exact .tail _ ih

theorem pick_map_inv (f : α → β) {xs : List α} (p : Pick b (xs.map f) zs) :
    ∃ a ys, Pick a xs ys ∧ f a=b ∧ ys.map f=zs := by
  induction xs generalizing zs with
  | nil => cases p
  | cons a xs ih =>
    cases p with
    | head => exact ⟨_,_,.head _,rfl,rfl⟩
    | tail _ h =>
      obtain ⟨c,rs,hp,rfl,rfl⟩ := ih h
      exact ⟨_,_,.tail a hp,rfl,rfl⟩

theorem wins_map {α β : Type} (f g : α→β) (A : α→α→Prop) (B : β→β→Prop)
    (ra : α→α→Nat→Nat) (rb : β→β→Nat→Nat) (ok : α→Prop)
    (rel : ∀ a b, ok a → ok b → (A a b ↔ B (f a) (g b)) ∧ ∀ x, ra a b x=rb (f a) (g b) x)
    (xs ys : List α) (goodx : ∀ a∈xs, ok a) (goody : ∀ b∈ys, ok b) (x : Nat) :
    Wins A ra xs ys x ↔ Wins B rb (xs.map f) (ys.map g) x := by
  have sub {a : α} {ls rs : List α} (h : Pick a ls rs) (hl : ∀ z∈ls, ok z) :
      ok a ∧ ∀ z∈rs, ok z :=
    ⟨hl _ ((pick_perm h).mem_iff.2 (.head _)), fun z hz => hl _ ((pick_perm h).mem_iff.2 (.tail _ hz))⟩
  generalize hn : xs.length = n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro hw
      cases hw with
      | done h => exact .done h
      | move hp reps =>
        apply Wins.move (pick_map f hp)
        intro b br hbr hab
        obtain ⟨bb,rr,pb,rfl,rfl⟩ := pick_map_inv g hbr
        have r := rel _ _ (sub hp goodx).1 (sub pb goody).1
        rw [← r.2]
        have lt := hp.length
        exact (ih _ (by omega) _ _ (sub hp goodx).2 (sub pb goody).2 _ rfl).1 (reps _ _ pb (r.1.2 hab))
    · intro hw
      generalize hfx : xs.map f=us at hw
      generalize hgy : ys.map g=vs at hw
      cases hw with
      | done h =>
        cases xs <;> cases ys <;> simp_all
        exact .done (by omega)
      | move hp reps =>
        rw [← hfx] at hp
        obtain ⟨a,rs,pa,rfl,rfl⟩ := pick_map_inv f hp
        apply Wins.move pa
        intro b br pb allow
        have r := rel _ _ (sub pa goodx).1 (sub pb goody).1
        have hp' := pick_map g pb
        rw [hgy] at hp'
        have hh := reps _ _ hp' (r.1.1 allow)
        have lt := pa.length
        rw [r.2]
        exact (ih _ (by omega) _ _ (sub pa goodx).2 (sub pb goody).2 _ rfl).2 hh

private theorem cap_fits (k d p : Nat) (hk : k≤d) (hp : p<2^k) : cap k (d-k) p < 2^d := by
  have total : 2^k * (2^(d-k)-1) + 2^k = 2^d := by
    have eq := Nat.pow_add 2 k (d-k)
    rw [show k+(d-k)=d by omega] at eq
    rw [eq]
    rw [Nat.mul_sub,Nat.mul_one]
    have hh := Nat.le_mul_of_pos_right (2^k) (Nat.two_pow_pos (d-k))
    omega
  unfold cap block
  omega

theorem masks_fit (I : Instance) (b : Bool) (a : Act) (h : Valid I a) : masks I b a < 2^(width I.n) := by
  cases a with
  | clause c => exact bits_lt _ _
  | ex i | opening i | closing i =>
    have hi := h.1
    have sc := scale i
    have s := S_pow i
    have h4 : 2^(3*i+4)=2*S i := by rw [Nat.pow_succ,← S_pow,Nat.mul_comm]
    cases b <;> simp only [masks,if_true,if_false,Bool.false_eq_true] <;>
      apply cap_fits <;> first | (dsimp [width]; omega) | omega

def card (I : Instance) (b : Bool) (a : Act) : Card (width I.n) :=
  ⟨a.suit,⟨masks I b a % 2^(width I.n),Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

def attackCards (I : Instance) := (cards I).map (card I true)
def defenseCards (I : Instance) := (cards I).map (card I false)

theorem balanced_encoding (I : Instance) : Balanced (attackCards I) (defenseCards I) := by
  intro k
  change count k ((cards I).map _) = count k ((cards I).map _)
  induction cards I with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,count,ih]; rfl

theorem true_iff_tagged (I : Instance) : TrueQBF I ↔
    LegalWin (fun a : Card (width I.n) => 2*a.mask) (fun b => 2*b.mask+1)
      (attackCards I) (defenseCards I) (2*K I.n) := by
  have hk : K I.n<2^(width I.n) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (by dsimp [K,width]; omega)
  apply Iff.trans _ (tagged_legal_iff_suited (balanced_encoding I) hk).symm
  apply (true_iff_suited_win I).trans
  apply wins_map (card I true) (card I false) _ _ _ _ (Valid I) _ _ _
    (fun a ha => (card_valid I a).1 ha) (fun a ha => (card_valid I a).1 ha)
  intro a b ha hb
  exact ⟨Iff.rfl,fun x => by simp [update,card,Nat.mod_eq_of_lt (masks_fit I true a ha),
    Nat.mod_eq_of_lt (masks_fit I false b hb)]⟩

end GardenFormula

/-! ## Garden -/

namespace NormalGarden
open SuitedGame GardenFormula

/-- A flower with mask p has p+1 green edges and a unit blossom of the indicated owner.
    The names of the hands are relative to the player whose turn it is. -/
structure Position where
  opposite : List Nat
  own : List Nat
  heaps : List Nat

inductive Move : Position → Position → Prop where
  | bare {as' bs hs rs h v} : Pick h hs rs → v<h →
      Move ⟨as',bs,hs⟩ ⟨bs,as',v::rs⟩
  | opponent {as' bs hs rs p v} : Pick p as' rs → v≤p →
      Move ⟨as',bs,hs⟩ ⟨bs,rs,v::hs⟩
  | owned {as' bs hs rs p v} : Pick p bs rs → v≤p+1 →
      Move ⟨as',bs,hs⟩ ⟨rs,as',v::hs⟩

def rank (s : Position) := (s.opposite.length+s.own.length,s.heaps.sum)

theorem pick_sum {a : Nat} (p : Pick a xs ys) : xs.sum=a+ys.sum := by
  induction p with
  | head => rfl
  | tail b _ ih => simp [List.sum_cons,ih,Nat.add_left_comm]

theorem xlc (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]

theorem xrc (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc,Nat.xor_comm b c,← Nat.xor_assoc]

theorem xzero (a b : Nat) : a ^^^ b = 0 ↔ a=b := by
  constructor
  · intro h; have eq := congrArg (fun k => k ^^^ b) h; simpa [Nat.xor_assoc] using eq
  · rintro rfl; simp

theorem move_lt (h : Move s t) : Prod.Lex (·<·) (·<·) (rank t) (rank s) := by
  cases h with
  | bare hp hv =>
    have eq := pick_sum hp
    unfold rank
    dsimp only
    rw [Nat.add_comm (List.length _) (List.length _)]
    apply Prod.Lex.right
    simp only [List.sum_cons]
    omega
  | opponent hp hv =>
    have e := hp.length
    apply Prod.Lex.left; dsimp; omega
  | owned hp hv =>
    have e := hp.length
    apply Prod.Lex.left; dsimp; omega

/-- Ordinary normal play. A position is winning exactly when a legal move leaves a loss. -/
def Win (s : Position) : Prop := ∃ t, ∃ _ : Move s t, ¬Win t
termination_by rank s
decreasing_by exact move_lt ‹_›

theorem win_iff (s : Position) : Win s ↔ ∃ t, Move s t ∧ ¬Win t := by
  rw [Win]; simp only [exists_prop]

def nim : List Nat → Nat
  | [] => 0
  | a::as' => a ^^^ nim as'

theorem nim_pick (p : Pick a xs ys) : nim xs = a ^^^ nim ys := by
  induction p with
  | head => rfl
  | tail b _ ih => simp [nim,ih,xlc]

theorem nim_append (xs ys : List Nat) : nim (xs++ys) = nim xs ^^^ nim ys := by
  induction xs with
  | nil => simp [nim]
  | cons a xs ih => simp [nim,ih,Nat.xor_assoc]

theorem nim_target (hs : List Nat) (x) (lt : x<nim hs) :
    ∃ h rs v, Pick h hs rs ∧ v<h ∧ (v ^^^ nim rs)=x := by
  induction hs generalizing x with
  | nil => simp [nim] at lt
  | cons p ps ih =>
    have cross := XorBounds.xor_cross x (p ^^^ nim ps) p lt
    simp only [xrc _ (nim ps) p, Nat.xor_self, Nat.zero_xor] at cross
    rcases cross with hl | hr
    · have eq : (p ^^^ nim ps) ^^^ p = nim ps := by simp [xrc]
      obtain ⟨h,rs,v,hp,hv,hx⟩ := ih (x ^^^ p) (by simpa only [eq] using hl)
      exact ⟨h,p::rs,v,.tail _ hp,hv,by simp [nim,xlc v p, hx,xlc p x]⟩
    · have eq : (x ^^^ (p ^^^ nim ps)) ^^^ p = x ^^^ nim ps := by rw [Nat.xor_assoc,xrc p _ p,Nat.xor_self,Nat.zero_xor]
      exact ⟨p,ps,x ^^^ nim ps,.head _,by simpa only [eq] using hr,by simp [Nat.xor_assoc]⟩

theorem bare_wins (hs : List Nat) : Win ⟨[],[],hs⟩ ↔ nim hs ≠ 0 := by
  generalize hn : hs.sum = n
  induction n using Nat.strongRecOn generalizing hs with
  | ind n ih =>
    rw [win_iff]
    constructor
    · rintro ⟨t,move,lose⟩
      cases move with
      | opponent hp _ => cases hp
      | owned hp _ => cases hp
      | @bare _ _ _ rs h v hp hv =>
        have eq := pick_sum hp
        have win := ih (v+rs.sum) (by omega) (v::rs) rfl
        have hh := nim_pick hp
        intro hz
        apply lose (win.2 ?_)
        rw [hz] at hh
        have eq' := (xzero _ _).mp hh.symm
        simpa [nim,xzero,←eq'] using (Nat.ne_of_lt hv)
    · intro nonzero
      obtain ⟨h,rs,v,hp,hv,he⟩ := nim_target hs 0 (by omega)
      have eq := pick_sum hp
      have win := ih (v+rs.sum) (by omega) (v::rs) rfl
      exact ⟨_,.bare hp hv,fun w => (win.1 w) he⟩

end NormalGarden

/-! ## Count -/

namespace NormalGarden
open SuitedGame GardenFormula

def stems (xs : List Nat) := nim (xs.map Nat.succ)

theorem stems_pick (p : Pick a xs ys) : stems xs = (a+1) ^^^ stems ys := nim_pick (pick_map Nat.succ p)

/-- A shadow Nim move reduces a heap or a stem while preserving legality for the owner. -/
theorem owner_zero_move (xs hs : List Nat) (hn : nim hs ^^^ stems xs ≠ 0 ∨ xs ≠ []) :
    ∃ rs ks, Move ⟨[],xs,hs⟩ ⟨rs,[],ks⟩ ∧ nim ks ^^^ stems rs = 0 := by
  by_cases ez : nim hs ^^^ stems xs = 0
  · have ne : xs ≠ [] := hn.resolve_left (by simp [ez])
    cases xs with
    | nil => contradiction
    | cons a xs =>
      exact ⟨xs,(a+1)::hs,.owned (.head _) (Nat.le_refl _),by
        simpa [stems,nim,Nat.xor_assoc,xlc] using ez⟩
  · have diff := mt (xzero _ _).2 ez
    rcases Nat.lt_or_gt_of_ne diff with h|h
    · obtain ⟨p,ts,v,hp,hv,he⟩ := nim_target (xs.map Nat.succ) (nim hs) h
      obtain ⟨a,rs,hpick,rfl,rfl⟩ := pick_map_inv Nat.succ hp
      exact ⟨rs,v::hs,.owned hpick (Nat.le_of_lt hv),by
        change (v ^^^ nim hs) ^^^ nim (List.map Nat.succ rs) = 0
        rw [xrc,he,Nat.xor_self]⟩
    · obtain ⟨p,rs,v,hp,hv,he⟩ := nim_target hs (stems xs) h
      exact ⟨xs,v::rs,.bare hp hv,by simp [nim,he]⟩

def MonoColor (s : Position) : Prop :=
  (s.opposite=[] → (nim s.heaps ^^^ stems s.own ≠0 ∨ s.own≠[]) → Win s) ∧
  (s.own=[] → nim s.heaps ^^^ stems s.opposite=0 → ¬Win s)

theorem one_color (s : Position) : MonoColor s := by
  apply (measureRank s)
where
  measureRank (s : Position) : MonoColor s := by
    constructor
    · rcases s with ⟨op,ow,hs⟩
      intro empty nonzero; change op=[] at empty; subst op
      obtain ⟨rs,ks,hm,zero⟩ := owner_zero_move ow hs nonzero
      exact (win_iff _).2 ⟨_,hm,(measureRank _).2 rfl zero⟩
    · rcases s with ⟨op,ow,hs⟩
      intro empty eq w; change ow=[] at empty; subst ow
      change nim hs ^^^ stems op = 0 at eq
      have eh := (xzero _ _).1 eq
      obtain ⟨t,hm,lose⟩ := (win_iff _).1 w
      apply lose
      apply (measureRank t).1
      · cases hm with
        | bare | opponent => rfl
        | owned hp _ => cases hp
      · cases hm with
        | owned hp _ => cases hp
        | @bare _ _ _ rs h v hp hv =>
          left
          change (v ^^^ nim rs) ^^^ stems op ≠ 0
          rw [← eh,nim_pick hp]
          rw [ne_eq,xzero]
          intro he
          have e := congrArg (· ^^^ nim rs) he
          simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
          omega
        | @opponent _ _ _ rs p v hp hv =>
          left
          change (v ^^^ nim hs) ^^^ stems rs ≠ 0
          rw [xrc,eh,stems_pick hp]
          intro he
          have h := (xzero _ _).1 he
          have e := congrArg (· ^^^ stems rs) h
          simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
          omega
  termination_by rank s
  decreasing_by all_goals subst_vars; exact move_lt ‹_›

theorem lex_chain {a b c : Nat × Nat} (p : Prod.Lex (·<·) (·<·) a b)
    (q : Prod.Lex (·<·) (·<·) b c) : Prod.Lex (·<·) (·<·) a c := by
  cases p <;> cases q <;> first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem more_wins (s : Position) (ahead : s.opposite.length<s.own.length) : Win s := by
  revert ahead
  apply (invImage rank Prod.instWellFoundedRelation).wf.induction s
  intro s ih ahead
  rcases s with ⟨op,ow,hs⟩
  cases op with
  | nil =>
    apply (one_color _).1 rfl (Or.inr ?_)
    intro he; change ow=[] at he; simp [he] at ahead
  | cons a rs =>
    let t : Position := ⟨ow,rs,0::hs⟩
    have hm : Move ⟨a::rs,ow,hs⟩ t := .opponent (.head _) (Nat.zero_le _)
    apply (win_iff _).2 ⟨t,hm,?_⟩
    rintro w
    obtain ⟨s',hn,lose⟩ := (win_iff _).1 w
    apply lose (ih s' (lex_chain (move_lt hn) (move_lt hm)) ?_)
    dsimp only [List.length_cons] at ahead
    dsimp [t] at hn
    cases hn with
    | bare => dsimp; omega
    | owned hp _ => have l := hp.length; dsimp; omega
    | opponent hp _ => have l := hp.length; dsimp; omega


end NormalGarden

/-! ## Bridge -/

namespace NormalGarden
open XorBounds SuitedGame GardenFormula

abbrev Cuts := @LegalWin Nat id id

theorem cuts_win (hw : Cuts xs ys (nim hs)) (len : xs.length=ys.length) : Win ⟨xs,ys,hs⟩ := by
  generalize he : nim hs = x at hw
  induction hw generalizing hs with
  | done h => exact (bare_wins _).2 (by omega)
  | @move a xs xr ys x v ha hv _ ih =>
    apply (win_iff _).2 ⟨_,.opponent ha hv,?_⟩
    intro other
    obtain ⟨t,hm,lose⟩ := (win_iff _).1 other
    have la := ha.length
    apply lose
    cases hm with
    | bare =>
      apply more_wins; dsimp; omega
    | owned hp _ =>
      have hl := hp.length
      apply more_wins; dsimp; omega
    | @opponent _ _ _ yr b w hb hbnd =>
      have lb := hb.length
      exact ih b yr hb w hbnd (by omega) (by simp [nim,he,Nat.xor_comm,Nat.xor_assoc,xlc])

theorem tall_cuts (p : Nat) (hp : p∈xs) (lt : ∀ b∈ys,b<p) (len : xs.length=ys.length) (x : Nat) :
    Cuts xs ys x := by
  apply legal_iff_extreme.2
  have aux (rs : List Nat) (bs : List Nat) (lt' : ∀ b∈bs,b<p) (size : rs.length+1=bs.length) (z : Nat) :
      Extreme id id (p::rs) bs z := by
    induction rs generalizing bs z with
    | nil =>
      apply Wins.move (.head _)
      intro b br picked _
      have l := picked.length
      have e : br=[] := List.length_eq_zero_iff.1 (by simp at size; omega)
      subst br
      apply Wins.done
      have bl := lt' b ((pick_perm picked).mem_iff.2 (.head _))
      have up := upper_mono p 0 z (Nat.zero_le _)
      rw [upper_zero] at up
      have cond := lower_eq_zero_iff b (upper p z)
      change 0 < lower b (upper p z)
      omega
    | cons q rs ih =>
      apply Wins.move (.tail p (.head rs))
      intro b br picked _
      have l := picked.length
      apply ih br (fun t ht => lt' t ((pick_perm picked).mem_iff.2 (.tail _ ht))) (by simp at size; omega)
  have perm := List.perm_cons_erase hp
  have sz := perm.length_eq
  exact wins_perm (aux (xs.erase p) ys lt (by simp at sz; omega) x) perm.symm (.refl _)

private theorem maximum (a : Nat) (as' : List Nat) : ∃ p ∈ a::as', ∀ b∈a::as',b≤p := by
  induction as' generalizing a with
  | nil => exact ⟨a,.head _,by simp⟩
  | cons t ts ih =>
    obtain ⟨p,hp,top⟩ := ih t
    by_cases h : a≤p
    · exact ⟨p,.tail _ hp,by intro b hb; rcases List.mem_cons.1 hb with rfl|hc; exact h; exact top _ hc⟩
    · exact ⟨a,.head _,by intro b hb; rcases List.mem_cons.1 hb with rfl|hc; omega; have := top b hc; omega⟩

def Disjoint (xs ys : List Nat) := ∀ p∈xs, ∀ q∈ys,p≠q

theorem full_iff_cuts (xs ys hs : List Nat) (len : xs.length=ys.length) (dis : Disjoint xs ys) :
    Win ⟨xs,ys,hs⟩ ↔ Cuts xs ys (nim hs) := by
  refine ⟨?_,fun h => cuts_win h len⟩
  generalize hh : xs.length = n
  induction n using Nat.strongRecOn generalizing xs ys hs with
  | ind n ih =>
    intro w
    cases xs with
    | nil =>
      cases ys with
      | nil => apply LegalWin.done; have := (bare_wins _).1 w; omega
      | cons => simp at len
    | cons a as' =>
      cases ys with
      | nil => simp at len
      | cons b bs =>
        obtain ⟨t,hm,lose⟩ := (win_iff _).1 w
        cases hm with
        | owned hp _ =>
          have l := hp.length
          simp only [List.length_cons] at l len
          exact False.elim (lose (more_wins _ (by dsimp; omega)))
        | bare =>
          obtain ⟨p,hp,mp⟩ := maximum a as'
          obtain ⟨q,hq,mq⟩ := maximum b bs
          have ne := dis p hp q hq
          by_cases tall : q<p
          · exact tall_cuts p hp (fun z hz => Nat.lt_of_le_of_lt (mq z hz) tall) len _
          · exact False.elim (lose (cuts_win (tall_cuts q hq
              (fun z hz => Nat.lt_of_le_of_lt (mp z hz) (by omega)) len.symm _) len.symm))
        | @opponent _ _ _ ar p v pa hv =>
          apply LegalWin.move pa hv
          intro q br pb z hz
          have mv : Move ⟨b::bs,ar,v::hs⟩ ⟨ar,br,z::v::hs⟩ := .opponent pb hz
          have ok : Win ⟨ar,br,z::v::hs⟩ := Classical.byContradiction (fun hn => lose ((win_iff _).2 ⟨_,mv,hn⟩))
          have la := pa.length
          have lb := pb.length
          have sep : Disjoint ar br := fun m hm k hk =>
            dis m ((pick_perm pa).mem_iff.2 (.tail _ hm)) k ((pick_perm pb).mem_iff.2 (.tail _ hk))
          have h := ih ar.length (by omega) ar br (z::v::hs) (by omega) sep rfl ok
          simpa only [nim,Nat.xor_assoc,Nat.xor_comm,xlc] using h

end NormalGarden

/-! ## Wrapper -/

namespace BareWrapper
open SuitedGame GardenFormula NormalGarden XorBounds VariableGates

abbrev X := @Extreme Nat id id
def liftHand (d : Nat) (xs : List Nat) := xs.map (2^d + ·)
def Small (d : Nat) (xs : List Nat) := ∀ a∈xs, a<2^d
def rnd (p q x : Nat) := lower q (upper p x)

theorem choose_cons {a b : α} {xs ys : List α} (hp : Pick a (b::xs) ys) :
    (a=b ∧ ys=xs) ∨ ∃ rs, Pick a xs rs ∧ ys=b::rs := by
  cases hp with
  | head => exact Or.inl ⟨rfl,rfl⟩
  | tail _ h => exact Or.inr ⟨_,h,rfl⟩

theorem small_pick (h : Small d xs) (hp : Pick p xs rs) : p<2^d ∧ Small d rs :=
  ⟨h _ ((pick_perm hp).mem_iff.2 (.head _)),fun _ ha => h _ ((pick_perm hp).mem_iff.2 (.tail _ ha))⟩

theorem small_cons (h : Small d (q::qs)) : q<2^d ∧ Small d qs :=
  ⟨h _ (.head _),fun _ ha => h _ (.tail _ ha)⟩

theorem rnd_fits (hp : p<2^d) (hx : x<2^d) : rnd p q x < 2^d := by
  have h := lower_le (upper p x) q 0 (Nat.zero_le _)
  simp only [Nat.xor_zero] at h
  exact Nat.lt_of_le_of_lt h (upper_fits _ _ _ hp hx)

theorem high_round (hp : p<2^d) (hq : q<2^d) (hx : x<2^(d+1)) :
    rnd (2^d+p) (2^d+q) x = if x<2^d then rnd p q x else 2^d-1-q := by
  simpa [rnd,cap,block] using capped_round d 1 p q x hp hq hx

theorem high_small (hp : p<2^d) (hq : q<2^d) (hx : x<2^(d+1)) :
    rnd (2^d+p) (2^d+q) x < 2^d := by
  rw [high_round hp hq hx]
  split
  · exact rnd_fits hp ‹_›
  · have h := Nat.two_pow_pos d; omega

theorem high_small_eq (hp : p<2^d) (hq : q<2^d) (hx : x<2^d) :
    rnd (2^d+p) (2^d+q) x = rnd p q x := by
  have hbig := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ d)
  rw [high_round hp hq (by omega), if_pos hx]

theorem lifted_iff {xs ys : List Nat} (ax : Small d xs) (by' : Small d ys) (hx : x<2^d) :
    X (liftHand d xs) (liftHand d ys) x ↔ X xs ys x := by
  generalize hn : xs.length=n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro w
      generalize h1 : liftHand d xs=ls at w
      generalize h2 : liftHand d ys=ms at w
      cases w with
      | done h =>
        cases xs <;> cases ys <;> simp_all [liftHand]
        exact .done (by omega)
      | move ha reps =>
        rw [← h1] at ha
        obtain ⟨p,rs,hp,rfl,rfl⟩ := pick_map_inv _ ha
        apply Wins.move hp
        intro q qs hq _
        have hh := pick_map (2^d+·) hq
        change Pick _ (liftHand d ys) _ at hh
        rw [h2] at hh
        have ww := reps _ _ hh trivial
        change X (liftHand d rs) (liftHand d qs) (rnd (2^d+p) (2^d+q) x) at ww
        have psmall := small_pick ax hp
        have qsmall := small_pick by' hq
        rw [high_small_eq psmall.1 qsmall.1 hx] at ww
        have len := hp.length
        exact (ih _ (by omega) psmall.2 qsmall.2 (rnd_fits psmall.1 hx) rfl).1 ww
    · intro w
      cases w with
      | done h => exact .done h
      | move hp reps =>
        apply Wins.move (pick_map (2^d+·) hp)
        intro q' rs' hq' _
        obtain ⟨q,qs,hq,rfl,rfl⟩ := pick_map_inv _ hq'
        change X _ _ (rnd (2^d+_) (2^d+q) x)
        have psmall := small_pick ax hp
        have qsmall := small_pick by' hq
        rw [high_small_eq psmall.1 qsmall.1 hx]
        have len := hp.length
        exact (ih _ (by omega) psmall.2 qsmall.2 (rnd_fits psmall.1 hx) rfl).2 (reps _ _ hq trivial)

theorem high_lead (ax : Small d xs) (by' : Small d ys) (hs : s<2^d)
    (hr : 2^d ≤ r) (hr' : r<2^(d+1)) (w : X xs ys s) : X (liftHand d xs) (liftHand d ys) r := by
  cases w with
  | done => apply Wins.done; have h := Nat.two_pow_pos d; omega
  | @move p xs rs ys s' hp reps =>
    apply Wins.move (pick_map (2^d+·) hp)
    intro q' qs' picked _
    obtain ⟨q,qs,hq,rfl,rfl⟩ := pick_map_inv _ picked
    change X _ _ (rnd (2^d+p) (2^d+q) r)
    have ps := small_pick ax hp
    have qs' := small_pick by' hq
    have hh := high_small ps.1 qs'.1 hr'
    apply (lifted_iff ps.2 qs'.2 hh).2
    apply extreme_mono (reps _ _ hq trivial)
    have eq := high_round ps.1 qs'.1 hr'
    rw [if_neg (by omega)] at eq
    have maxEq : lower q (2^d-1) = 2^d-1-q := by
      obtain ⟨v,hv,ev⟩ := lower_attained q (2^d-1)
      have eql := lower_le (2^d-1) q q (Nat.le_refl _)
      rw [full_xor d v (by omega)] at ev
      rw [full_xor d q qs'.1] at eql
      omega
    rw [eq,← maxEq]
    change lower q (upper p s) ≤ lower q (2^d-1)
    exact lower_mono _ _ _ (by have hu := upper_fits _ _ _ ps.1 hs; omega)

theorem lower0 (x : Nat) : lower 0 x=x := rfl
theorem upper_swap (p z : Nat) : upper p z=upper z p := by
  have comp (a b x : Nat) : upper a (upper b x) ≤ upper b (upper a x) := by
    obtain ⟨v,hv,he⟩ := upper_attained a (upper b x)
    obtain ⟨w,hw,hw'⟩ := upper_attained b x
    have m := upper_mono b (x ^^^ v) (upper a x) (le_upper x a v hv)
    rw [he, hw', xrc]
    exact Nat.le_trans (le_upper _ _ _ hw) m
  have h := Nat.le_antisymm (comp p z 0) (comp z p 0)
  simpa [upper_zero] using h

theorem low_reset (hz : z<2^d) (hx : x<2^d) : rnd z (2^d+q) x=0 :=
  (lower_eq_zero_iff _ _).2 (by have hh := upper_fits _ _ _ hz hx; omega)

end BareWrapper

/-! ## ZeroStart -/

namespace BareWrapper
open SuitedGame GardenFormula XorBounds VariableGates

private theorem replaced_reply (q : Nat) (ax : Small d xs) (by' : Small d (q::ys))
    (hs : s<2^d) (hr : r<2^d) (w : X xs (q::ys) s) :
    X (liftHand d xs) (0::liftHand d ys) r := by
  generalize hn : xs.length=n
  induction n using Nat.strongRecOn generalizing xs ys s r with
  | ind n ih =>
    cases w with
    | @move p xs rs _ _ hp reps =>
      have ps := small_pick ax hp
      have qsmall := small_cons by'
      apply Wins.move (pick_map (2^d+·) hp)
      intro b bs hbr _
      rcases choose_cons hbr with ⟨rfl,rfl⟩|⟨qs',hqs,rfl⟩
      · have win := reps q ys (.head _) trivial
        change X _ _ (rnd (2^d+p) 0 r)
        have eq : rnd (2^d+p) 0 r = 2^d+upper p r := by
          simpa [rnd,lower0,block] using upper_tagged d 1 p r ps.1 hr
        rw [eq]
        exact high_lead ps.2 qsmall.2 (rnd_fits ps.1 hs) (by omega)
          (by rw [Nat.pow_succ]; have f := upper_fits _ _ _ ps.1 hr; omega) win
      · obtain ⟨b',qs,hb,rfl,rfl⟩ := pick_map_inv _ hqs
        have bs := small_pick qsmall.2 hb
        have sub := reps b' (q::qs) (.tail q hb) trivial
        change X _ _ (rnd (2^d+p) (2^d+b') r)
        rw [high_small_eq ps.1 bs.1 hr]
        have len := hp.length
        exact ih _ (by omega) ps.2 (fun a ha => by
          rcases List.mem_cons.1 ha with rfl|hc; exact qsmall.1; exact bs.2 a hc)
          (rnd_fits ps.1 hs) (rnd_fits ps.1 hr) sub rfl

theorem seed_win (ax : Small d xs) (by' : Small d ys) (hz : z<2^d) (w : X xs ys z) :
    X (z::liftHand d xs) (0::liftHand d ys) 0 := by
  apply Wins.move (.head _)
  intro b bs hp _
  rcases choose_cons hp with ⟨rfl,rfl⟩|⟨rs,pr,rfl⟩
  · change X _ _ (rnd z 0 0)
    rw [rnd,upper_zero,lower0]
    exact (lifted_iff ax by' hz).2 w
  · obtain ⟨q,qs,hq,rfl,rfl⟩ := pick_map_inv _ pr
    have perm := pick_perm hq
    change X _ _ (rnd z (2^d+q) 0)
    rw [low_reset hz (Nat.two_pow_pos d)]
    exact replaced_reply q ax (fun a ha => by' a (perm.mem_iff.2 ha)) hz (Nat.two_pow_pos _) (wins_perm w (.refl _) perm)

private theorem losing_reply (w : ¬X xs ys s) (hp : Pick p xs rs) :
    ∃ q qr, Pick q ys qr ∧ ¬X rs qr (rnd p q s) := by
  apply Classical.byContradiction
  intro no
  apply w (Wins.move hp ?_)
  intro q qr hq _
  exact Classical.byContradiction (fun hn => no ⟨q,qr,hq,hn⟩)

private theorem reserved_loss (hz : z<2^d) (ax : Small d xs) (by' : Small d ys) (hq : q<2^d)
    (hs : s<2^d) (hr : r<2^(d+1)) (pay : rnd z (2^d+q) r ≤ s) (lose : ¬X xs ys s) :
    ¬X (z::liftHand d xs) ((2^d+q)::liftHand d ys) r := by
  generalize hn : xs.length=n
  induction n using Nat.strongRecOn generalizing xs ys s r q with
  | ind n ih =>
    intro realWin
    cases realWin with
    | @move a _ ar _ _ pa rep =>
      have realChild := rep (2^d+q) (liftHand d ys) (.head _) trivial
      rcases choose_cons pa with ⟨rfl,rfl⟩|⟨rs,pr,rfl⟩
      · exact lose (extreme_mono ((lifted_iff ax by' (Nat.lt_of_le_of_lt pay hs)).1 realChild) pay)
      · obtain ⟨p,ps,hp,rfl,rfl⟩ := pick_map_inv _ pr
        obtain ⟨b,bs,hb,losingSub⟩ := losing_reply lose hp
        have ps' := small_pick ax hp
        have bs' := small_pick by' hb
        have small := high_small ps'.1 hq hr
        have perm := (pick_perm hb).map (2^d+·)
        have small2 := Nat.lt_trans small ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (Nat.lt_succ_self d))
        have child := wins_perm realChild (.refl _) perm
        have len := hp.length
        exact ih _ (by omega) ps'.2 bs'.2 bs'.1 (rnd_fits ps'.1 hs) small2
          (by rw [low_reset hz small]; omega) losingSub rfl child

theorem seed_loss (ax : Small d xs) (by' : Small d ys) (hz : z<2^d) (lose : ¬X xs ys z) :
    ¬X (z::liftHand d xs) (0::liftHand d ys) 0 := by
  intro realWin
  cases realWin with
  | @move a _ ar _ _ hp reps =>
    have low := reps 0 (liftHand d ys) (.head _) trivial
    rcases choose_cons hp with ⟨rfl,rfl⟩|⟨rs,pr,rfl⟩
    · change X _ _ (rnd _ 0 0) at low
      rw [rnd,upper_zero,lower0] at low
      exact lose ((lifted_iff ax by' hz).1 low)
    · obtain ⟨p,ps,hraw,rfl,rfl⟩ := pick_map_inv _ pr
      obtain ⟨b,bs,hb,ls⟩ := losing_reply lose hraw
      have ps' := small_pick ax hraw
      have bs' := small_pick by' hb
      change X _ _ (rnd (2^d+p) 0 0) at low
      rw [rnd,upper_zero,lower0] at low
      have perm := (pick_perm hb).map (2^d+·)
      apply reserved_loss hz ps'.2 bs'.2 bs'.1 (rnd_fits ps'.1 hz)
        (by rw [Nat.pow_succ]; omega) _ ls (wins_perm low (.refl _) perm)
      have u := upper_low d 1 z p hz ps'.1
      have l := lower_tagged d 1 b (upper z p) bs'.1 (upper_fits _ _ _ hz ps'.1)
      simp only [block,Nat.mul_one] at u l
      unfold rnd
      rw [u,l,upper_swap z p]
      exact Nat.le_refl _

theorem zero_start_iff (ax : Small d xs) (by' : Small d ys) (hz : z<2^d) :
    X (z::liftHand d xs) (0::liftHand d ys) 0 ↔ X xs ys z :=
  ⟨fun h => Classical.byContradiction (fun l => seed_loss ax by' hz l h),seed_win ax by' hz⟩

end BareWrapper

/-! ## Reduction -/

namespace Hackengarden
open GardenFormula SuitedGame NormalGarden BareWrapper XorBounds

def baseA (I : Instance) := (attackCards I).map (fun a => 2*a.mask)
def baseB (I : Instance) := (defenseCards I).map (fun b => 2*b.mask+1)
def seed (I : Instance) := 2*K I.n
def field (I : Instance) := width I.n + 2*(I.n+I.c)+5
def red (I : Instance) := seed I :: liftHand (field I) (baseA I)
def blue (I : Instance) := 0 :: liftHand (field I) (baseB I)

/-- The output has no bare stems. The list entries are cut masks, one below the stem heights. -/
def garden (I : Instance) : Position := ⟨red I,blue I,[]⟩

theorem base_equiv (I : Instance) : TrueQBF I ↔ X (baseA I) (baseB I) (seed I) := by
  apply (true_iff_tagged I).trans
  apply legal_iff_extreme.trans
  apply wins_map (fun a => 2*Card.mask a) (fun b => 2*Card.mask b+1) _ _ _ _ (fun _ => True)
  · intros; exact ⟨Iff.rfl,fun _ => rfl⟩
  · intros; trivial
  · intros; trivial

theorem suit_bound (I : Instance) {a : Act} (h : Valid I a) : a.suit ≤ 2*(I.n+I.c)+1 := by
  cases a <;> simp only [Act.suit,Valid] at * <;> omega

theorem physical_bound (I : Instance) {a : Act} (hv : Valid I a) (b : Bool) :
    2*(card I b a).mask+1 < 2^(field I) := by
  let k := a.suit
  have bound := suit_bound I hv
  have pay := (card I b a).payload.isLt
  have maxTag : tag k+1 ≤ 2^(k+2) := by
    unfold tag; rw [Nat.pow_succ 2 (k+1)]; have := Nat.two_pow_pos (k+1); omega
  have small : (card I b a).mask < 2^(width I.n+(k+2)) := by
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_left (2^(width I.n)) maxTag
    rw [Nat.mul_add,Nat.mul_one] at h
    change 2^(width I.n)*tag k+(card I b a).payload.val < _
    omega
  have upper := Nat.pow_le_pow_right (by decide : 0<2)
    (show width I.n+(k+2)+1 ≤ field I by dsimp [field,k]; omega)
  rw [Nat.pow_succ] at upper
  omega

theorem small_A (I : Instance) : Small (field I) (baseA I) := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.1 ha
  have hh := physical_bound I ((card_valid I t).1 ht) true
  omega

theorem small_B (I : Instance) : Small (field I) (baseB I) := by
  intro v hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hb
  exact physical_bound I ((card_valid I t).1 ht) false

theorem small_seed (I : Instance) : seed I < 2^(field I) := by
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2
    (show 3*I.n+1 < field I by dsimp [field,width]; omega)
  simpa [seed,K,Nat.pow_succ,Nat.mul_comm] using h

theorem separation (I : Instance) : Disjoint (red I) (blue I) := by
  intro p hp q hq
  rcases List.mem_cons.1 hp with rfl|hp <;> rcases List.mem_cons.1 hq with rfl|hq
  · dsimp [seed,K]; have h := Nat.two_pow_pos (3*I.n); omega
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hq
    have h := small_seed I; omega
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hp
    have h := Nat.two_pow_pos (field I); omega
  · obtain ⟨p,pa,rfl⟩ := List.mem_map.1 hp
    obtain ⟨q,qb,rfl⟩ := List.mem_map.1 hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.1 pa
    obtain ⟨b,_,rfl⟩ := List.mem_map.1 qb
    omega

theorem balanced (I : Instance) : (red I).length=(blue I).length := by
  simp [red,blue,liftHand,baseA,baseB,attackCards,defenseCards]

/-- End-to-end reduction. Win quantifies over all moves of the original unit flowers. -/
theorem qbf_iff_normal_play (I : Instance) : TrueQBF I ↔ Win (garden I) := by
  apply (base_equiv I).trans
  apply (zero_start_iff (small_A I) (small_B I) (small_seed I)).symm.trans
  apply legal_iff_extreme.symm.trans
  exact (full_iff_cuts (red I) (blue I) [] (balanced I) (separation I)).symm

theorem card_count (I : Instance) : (red I).length ≤ 2*I.n+I.c+1 := by
  have h (js : List Nat) : (js.flatMap (varCards I)).length ≤ 2*js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have v : (varCards I j).length ≤ 2 := by cases e : I.univ j <;> simp [varCards,e]
      omega
  have bound := h (List.range I.n)
  simpa [red,liftHand,baseA,attackCards,cards,Nat.add_assoc] using
    (show ((List.range I.n).flatMap (varCards I)).length + I.c+1 ≤ 2*I.n+I.c+1 by simp only [List.length_range] at bound; omega)

theorem stem_bound (I : Instance) (p : Nat) (hp : p∈red I ∨ p∈blue I) :
    p+1 ≤ 2^(field I+1) := by
  rw [Nat.pow_succ]
  rcases hp with h|h <;> rcases List.mem_cons.1 h with rfl|hm
  · have h := small_seed I; omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hm; have h := small_A I _ hv; omega
  · have h := Nat.two_pow_pos (field I); omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hm; have h := small_B I _ hv; omega

/-- Both input lists use innermost-variable-first order. Short rows pad with absent literals. -/
structure QCNF where
  quantifiers : List Bool
  rows : List (List (Option Bool))
deriving Repr

def QCNF.toInstance (f : QCNF) : Instance where
  n := f.quantifiers.length
  c := f.rows.length
  univ i := f.quantifiers[i]?.getD false
  literal c i := ((f.rows[c]?.getD [])[i]?.getD none)

def encode (f : QCNF) := garden f.toInstance

theorem encode_correct (f : QCNF) : TrueQBF f.toInstance ↔ Win (encode f) := qbf_iff_normal_play _

end Hackengarden

/-! ## Neutral -/

namespace NormalGarden
open SuitedGame GardenFormula

/-- The larger position contains extra conjugate flowers and pairs of equal bare heaps. -/
structure Matching (s t : Position) (flowers twins : List Nat) : Prop where
  op : t.opposite.Perm (s.opposite++flowers)
  ow : t.own.Perm (s.own++flowers)
  hs : t.heaps.Perm (s.heaps++twins++twins)

def Pairs (s t : Position) := ∃ fs js, Matching s t fs js

theorem transport_pick [DecidableEq α] {a : α} {xs ys rs : List α} (h : xs.Perm ys)
    (p : Pick a xs rs) : ∃ qs, Pick a ys qs ∧ rs.Perm qs := by
  have pp := pick_perm p
  have hi := h.mem_iff.1 (pp.mem_iff.2 (.head _))
  exact ⟨_,pick_erase hi,(pp.symm.trans (h.trans (List.perm_cons_erase hi))).cons_inv⟩

theorem pick_append {a : α} (p : Pick a xs ys) (zs : List α) : Pick a (xs++zs) (ys++zs) := by
  induction p with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem append_pick {a : α} (xs : List α) (p : Pick a ys zs) : Pick a (xs++ys) (xs++zs) := by
  induction xs with
  | nil => exact p
  | cons _ _ ih => exact .tail _ ih

theorem split_pick {a : α} (xs ys : List α) (h : Pick a (xs++ys) zs) :
    (∃ rs, Pick a xs rs ∧ zs=rs++ys) ∨ (∃ ts, Pick a ys ts ∧ zs=xs++ts) := by
  induction xs generalizing zs with
  | nil => exact Or.inr ⟨_,h,rfl⟩
  | cons b xs ih =>
    cases h with
    | head => exact Or.inl ⟨_,.head _,rfl⟩
    | tail _ hp =>
      rcases ih hp with ⟨rs,hr,rfl⟩|⟨ts,ht,rfl⟩
      · exact Or.inl ⟨_,.tail _ hr,rfl⟩
      · exact Or.inr ⟨_,ht,rfl⟩

private theorem lift_move (h : Matching s t fs js) (m : Move s u) :
    ∃ v, Move t v ∧ Matching u v fs js := by
  rcases t with ⟨xo,yo,heaps⟩
  cases m with
  | bare p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.hs.symm (pick_append (pick_append p js) js)
    exact ⟨_,.bare pr hv,h.ow,h.op,eq.symm.cons _⟩
  | opponent p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.op.symm (pick_append p fs)
    exact ⟨_,.opponent pr hv,h.ow,eq.symm,h.hs.cons _⟩
  | owned p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.ow.symm (pick_append p fs)
    exact ⟨_,.owned pr hv,eq.symm,h.op,h.hs.cons _⟩

theorem mirror_heaps (hs js : List Nat) (v : Nat) :
    (v::v::(hs++js++js)).Perm (hs++(v::js)++(v::js)) := by
  apply List.perm_iff_count.2
  intro n; simp only [List.count_cons,List.count_append]; omega

private theorem project_move (h : Matching s t fs js) (m : Move t u) :
    (∃ v, Move s v ∧ Pairs v u) ∨ (∃ v, Move u v ∧ Pairs s v) := by
  rcases s with ⟨so,sw,sh⟩
  cases m with
  | @opponent xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.op hp
    rcases split_pick so fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.opponent pa hv,fs,js,h.ow,pm,h.hs.cons _⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.ow.symm (append_pick sw pf)
      exact Or.inr ⟨_,.opponent pb hv,fr,v::js,pm,pp.symm,((h.hs.cons v).cons v).trans (mirror_heaps _ _ _)⟩
  | @owned xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.ow hp
    rcases split_pick sw fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.owned pa hv,fs,js,pm,h.op,h.hs.cons _⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.op.symm (append_pick so pf)
      exact Or.inr ⟨_,.owned pb hv,fr,v::js,pp.symm,pm,((h.hs.cons v).cons v).trans (mirror_heaps _ _ _)⟩
  | @bare xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.hs hp
    have hdouble : (sh++js++js).Perm (sh++(js++js)) := by simp [List.append_assoc]
    obtain ⟨qs',picked',pm'⟩ := transport_pick hdouble picked
    rcases split_pick sh (js++js) picked' with ⟨ar,pa,rfl⟩|⟨br,pb,rfl⟩
    · exact Or.inl ⟨_,.bare pa hv,fs,js,h.ow,h.op,by
        have h' := (pm.trans pm').cons v
        simpa [List.append_assoc] using h'⟩
    · have doubled {fr : List Nat} (pf : Pick p js fr) (left : br.Perm (js++fr)) :
          ∃ t, Move ⟨ys,xs,v::rs⟩ t ∧ Pairs ⟨so,sw,sh⟩ t := by
        have hres := (((pm.trans pm').trans (left.append_left sh)).cons v)
        obtain ⟨hr,ph,pr⟩ := transport_pick hres.symm
          (Pick.tail v (append_pick sh (pick_append pf fr)))
        exact ⟨_,.bare ph hv,fs,v::fr,h.op,h.ow,by
          have hh := (pr.symm.cons v)
          apply hh.trans
          apply List.perm_iff_count.2; intro n
          simp only [List.count_cons,List.count_append]; omega⟩
      right
      rcases split_pick js js pb with ⟨fr,pf,rfl⟩|⟨fr,pf,rfl⟩
      · exact doubled pf List.perm_append_comm
      · exact doubled pf (.refl _)

/-- Copycat cancellation, including replies to arbitrary moves on the bare stems. -/
theorem cancel_pairs (h : Pairs s t) : Win t ↔ Win s := by
  revert s
  apply (invImage rank Prod.instWellFoundedRelation).wf.induction t
  intro t ih s hp
  obtain ⟨fs,js,h⟩ := hp
  constructor
  · intro win
    obtain ⟨u,mu,lose⟩ := (win_iff _).1 win
    rcases project_move h mu with ⟨v,mv,hp⟩|⟨v,mv,hp⟩
    · exact (win_iff _).2 ⟨v,mv,fun hw => lose ((ih u (move_lt mu) hp).2 hw)⟩
    · apply (ih v (lex_chain (move_lt mv) (move_lt mu)) hp).1
      exact Classical.byContradiction (fun no => lose ((win_iff _).2 ⟨v,mv,no⟩))
  · intro win
    obtain ⟨v,mv,lose⟩ := (win_iff _).1 win
    obtain ⟨u,mu,hp⟩ := lift_move h mv
    exact (win_iff _).2 ⟨u,mu,fun w => lose ((ih u (move_lt mu) ⟨_,_,hp⟩).1 w)⟩

end NormalGarden

/-! ## Decision -/

namespace NormalGarden
open SuitedGame GardenFormula

def prune : List Nat → List Nat → List Nat × List Nat
  | [],bs => ([],bs)
  | p::ps,bs =>
    if p∈bs then prune ps (bs.erase p) else
      let r := prune ps bs
      (p::r.1,r.2)

theorem prune_spec (ps bs : List Nat) :
    let r := prune ps bs
    Disjoint r.1 r.2 ∧ ∃ fs, ps.Perm (r.1++fs) ∧ bs.Perm (r.2++fs) := by
  induction ps generalizing bs with
  | nil =>
    refine ⟨?_,[],.nil,by simp [prune]⟩
    intro _ h; cases h
  | cons p ps ih =>
    dsimp only [prune]
    split
    next hp =>
      obtain ⟨dis,fs,pa,pb⟩ := ih (bs.erase p)
      exact ⟨dis,p::fs,(pa.cons p).trans List.perm_middle.symm,
        (List.perm_cons_erase hp).trans ((pb.cons p).trans List.perm_middle.symm)⟩
    next hp =>
      obtain ⟨dis,fs,pa,pb⟩ := ih bs
      refine ⟨?_,fs,pa.cons p,pb⟩
      intro m hm k hk he
      rcases List.mem_cons.1 hm with rfl|ha
      · subst k
        exact hp (pb.mem_iff.2 (List.mem_append_left _ hk))
      · exact dis m ha k hk he

theorem prune_equiv (ps bs hs : List Nat) :
    Win ⟨ps,bs,hs⟩ ↔ Win ⟨(prune ps bs).1,(prune ps bs).2,hs⟩ := by
  obtain ⟨_,fs,pa,pb⟩ := prune_spec ps bs
  exact cancel_pairs ⟨fs,[],pa,pb,by simp⟩

theorem behind_only (ps bs hs : List Nat) (len : bs.length<ps.length) :
    Win ⟨ps,bs,hs⟩ ↔ ∃ p rs v, Pick p ps rs ∧ v≤p ∧ ¬Win ⟨bs,rs,v::hs⟩ := by
  rw [win_iff]
  constructor
  · rintro ⟨t,m,lose⟩
    cases m with
    | bare => exact False.elim (lose (more_wins _ len))
    | owned hp _ => have l := hp.length; exact False.elim (lose (more_wins _ (by dsimp; omega)))
    | opponent hp hv => exact ⟨_,_,_,hp,hv,lose⟩
  · rintro ⟨_,_,_,hp,hv,lose⟩; exact ⟨_,.opponent hp hv,lose⟩

/-- Tail-recursive scan over a binary counter. No list of the remnants is constructed. -/
def anyUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => if f (n+1) then true else anyUpTo f n

theorem any_spec (f : Nat → Bool) (n : Nat) : anyUpTo f n = true ↔ ∃ v≤n, f v=true := by
  induction n with
  | zero => simp [anyUpTo]
  | succ n ih =>
    simp only [anyUpTo]
    cases e : f (n+1)
    · simp only [Bool.false_eq_true,if_false,ih]
      constructor
      · rintro ⟨v,h,ok⟩; exact ⟨v,by omega,ok⟩
      · rintro ⟨v,h,ok⟩
        have hh : v≠n+1 := by intro he; subst v; simp [e] at ok
        exact ⟨v,by omega,ok⟩
    · simp only [if_true,true_iff]
      exact ⟨_,Nat.le_refl _,e⟩

/-- A round scans one attacking card and remnant, then one responding card and remnant. -/
def cutDec : Nat → List Nat → List Nat → Nat → Bool
  | 0,_,_,x => decide (0<x)
  | k+1,ps,bs,x => ps.any fun p => anyUpTo (fun v =>
      !bs.any (fun b => anyUpTo (fun w => !cutDec k (ps.erase p) (bs.erase b) ((x ^^^ v) ^^^ w)) b)) p

theorem cuts_perm (h : Cuts ps bs x) (pa : ps.Perm rs) (pb : bs.Perm ts) : Cuts rs ts x :=
  legal_iff_extreme.2 (wins_perm (legal_iff_extreme.1 h) pa pb)

theorem cutDec_correct (k : Nat) (ps bs : List Nat) (x : Nat) (lp : ps.length=k) (lb : bs.length=k) :
    cutDec k ps bs x = true ↔ Cuts ps bs x := by
  induction k generalizing ps bs x with
  | zero =>
    have ep := List.length_eq_zero_iff.1 lp
    have eb := List.length_eq_zero_iff.1 lb
    subst ps; subst bs
    simp only [cutDec,decide_eq_true_eq]
    exact ⟨LegalWin.done,fun h => by cases h with | done h => exact h | move hp _ _ => cases hp⟩
  | succ k ih =>
    simp only [cutDec,List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · rintro ⟨p,hp,v,hv,won⟩
      apply LegalWin.move (pick_erase hp) hv
      intro b br pb w hw
      have bmem := (pick_perm pb).mem_iff.2 (.head _)
      have one : (bs.any fun b => anyUpTo (fun w =>
          !cutDec k (ps.erase p) (bs.erase b) ((x ^^^ v) ^^^ w)) b) ≠ true := won
      have ok : cutDec k (ps.erase p) (bs.erase b) ((x ^^^ v) ^^^ w) = true := by
        cases e : cutDec k (ps.erase p) (bs.erase b) ((x ^^^ v) ^^^ w)
        · exact False.elim (one (List.any_eq_true.2 ⟨b,bmem,(any_spec _ _).2 ⟨w,hw,by simp [e]⟩⟩))
        · rfl
      have la := (pick_erase hp).length
      have lc := (pick_erase bmem).length
      exact cuts_perm ((ih _ _ _ (by omega) (by omega)).1 ok) (.refl _)
        (((List.perm_cons_erase bmem).symm.trans (pick_perm pb)).cons_inv)
    · intro win
      cases win with
      | done => simp at lp
      | @move p ps rs bs x v hp hv reps =>
        have pm := (pick_perm hp).mem_iff.2 (.head _)
        refine ⟨p,pm,v,hv,?_⟩
        intro bad
        obtain ⟨b,bm,why⟩ := List.any_eq_true.1 bad
        obtain ⟨w,hw,hh⟩ := (any_spec _ _).1 why
        have sub := reps b (bs.erase b) (pick_erase bm) w hw
        have pp := ((pick_perm hp).symm.trans (List.perm_cons_erase pm)).cons_inv
        have la := (pick_erase pm).length
        have lc := (pick_erase bm).length
        have h := (ih _ _ _ (by omega) (by omega)).2 (cuts_perm sub pp (.refl _))
        simp [h] at hh

def solve (s : Position) : Bool :=
  let r := prune s.opposite s.own
  let ps := r.1
  let bs := r.2
  let x := nim s.heaps
  if ps.length < bs.length then true
  else if ps.length = bs.length then cutDec ps.length ps bs x
  else if ps.length = bs.length+1 then
    ps.any (fun p => anyUpTo (fun v => !cutDec bs.length bs (ps.erase p) (v ^^^ x)) p)
  else false

theorem solve_correct (s : Position) : solve s=true ↔ Win s := by
  rcases s with ⟨ps,bs,hs⟩
  rw [prune_equiv]
  have info := (prune_spec ps bs).1
  unfold solve; dsimp only
  generalize er : prune ps bs=r at *
  rcases r with ⟨a,b⟩
  dsimp only at *
  split
  next lt => exact ⟨fun _ => more_wins _ lt,fun _ => rfl⟩
  next ge =>
    split
    next eq =>
      exact (cutDec_correct _ _ _ _ rfl eq.symm).trans (full_iff_cuts _ _ _ eq info).symm
    next ne =>
      rw [behind_only _ _ _ (by omega)]
      split
      next len =>
        simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
        have child (p : Nat) (hp : p∈a) (v : Nat) :
            cutDec b.length b (a.erase p) (v ^^^ nim hs)=true ↔ Win ⟨b,a.erase p,v::hs⟩ := by
          have pr := pick_erase hp
          have l := pr.length
          apply (cutDec_correct _ _ _ _ rfl (by omega)).trans
          apply (full_iff_cuts b (a.erase p) (v::hs) (by omega) _).symm
          intro m hm k hk alsoeq
          exact info k ((pick_perm pr).mem_iff.2 (.tail _ hk)) m hm alsoeq.symm
        constructor
        · rintro ⟨p,hp,v,hv,no⟩
          exact ⟨p,a.erase p,v,pick_erase hp,hv,fun w => no ((child p hp v).2 w)⟩
        · rintro ⟨p,rs,v,hp,hv,no⟩
          have pm := (pick_perm hp).mem_iff.2 (.head _)
          refine ⟨p,pm,v,hv,fun w => no ?_⟩
          have perm := ((List.perm_cons_erase pm).symm.trans (pick_perm hp)).cons_inv
          exact (cancel_pairs (s:=⟨b,rs,v::hs⟩) (t:=⟨b,a.erase p,v::hs⟩)
            ⟨[],[],by simp,by simpa using perm,by simp⟩).1 ((child _ pm _).1 w)
      next n =>
        constructor
        · intro h; contradiction
        · rintro ⟨_,rs,_,hp,_,no⟩
          have l := hp.length
          exact False.elim (no (more_wins _ (by dsimp; omega)))

end NormalGarden

/-! ## Examples -/

namespace Hackengarden
open GardenFormula NormalGarden SuitedGame XorBounds

def evalBool (I : Instance) : Nat → (Nat → Bool) → Bool
  | 0, v => (List.range I.c).all fun c => (List.range I.n).any fun i => decide (I.literal c i = some (v i))
  | k+1, v =>
    if I.univ k then evalBool I k (put v k false) && evalBool I k (put v k true)
    else evalBool I k (put v k false) || evalBool I k (put v k true)

theorem evalBool_correct (I : Instance) (k : Nat) (v : Nat → Bool) : evalBool I k v=true ↔ eval I k v := by
  induction k generalizing v with
  | zero => simp [evalBool,eval,matrix]
  | succ k ih =>
    cases h : I.univ k <;> simp only [evalBool,eval,h,if_true,if_false,Bool.false_eq_true,
      Bool.and_eq_true,Bool.or_eq_true,ih]
    · exact ⟨fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩),
        fun ⟨b,hb⟩ => by cases b; exact Or.inl hb; exact Or.inr hb⟩
    · exact ⟨fun h b => by cases b; exact h.1; exact h.2, fun h => ⟨h false,h true⟩⟩

private def different := [[some true,some true],[some false,some false]]

theorem forall_exists_example : Win (encode ⟨[false,true],different⟩) :=
  (encode_correct _).1 ((evalBool_correct _ _ _).1 (by decide))

theorem exists_forall_example : ¬Win (encode ⟨[true,false],different⟩) := by
  intro w
  have h := (evalBool_correct _ _ _).2 ((encode_correct _).2 w)
  have e : evalBool (QCNF.toInstance ⟨[true,false],different⟩) 2 (fun _ => false)=false := by decide
  exact Bool.noConfusion (e.symm.trans h)

end Hackengarden

/-! ## StackMachine -/

namespace GardenSearch
open SuitedGame GardenFormula NormalGarden BareWrapper

structure Node where
  hand : List Nat
  other : List Nat
  score : Nat
deriving DecidableEq

def Node.size (s : Node) := s.hand.length+s.other.length

def Answer (k : Nat) (s : Node) : Bool :=
  match k with
  | 0 => decide (0<s.score)
  | k+1 => if s.hand=[] then decide (0<s.score) else
      s.hand.any (fun p => anyUpTo (fun v =>
        !Answer k ⟨s.other,s.hand.erase p,s.score ^^^ v⟩) p)

theorem answer_two (ls rs : List Nat) (x : Nat) (m : Nat)
    (l : ls.length=m) (r : rs.length=m) :
    Answer (2*m) ⟨ls,rs,x⟩ = cutDec m ls rs x := by
  induction m generalizing ls rs x with
  | zero => rfl
  | succ m ih =>
    have ll : ls≠[] := by intro e; simp [e] at l
    have rr : rs≠[] := by intro e; simp [e] at r
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [Answer,ll,rr,if_false,cutDec]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff] at *
    apply exists_congr; intro p
    refine and_congr_right ?_
    intro hp
    apply exists_congr; intro v
    apply and_congr_right; intro _
    apply not_congr
    simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
    apply exists_congr; intro q
    apply and_congr_right; intro hq
    apply exists_congr; intro w
    apply and_congr_right; intro _
    have a := (pick_erase hp).length
    have b := (pick_erase hq).length
    rw [ih _ _ _ (by omega) (by omega)]

def full (d : Nat) := 2^(2*d)
def choice (d j : Nat) := (j / 2^d,j % 2^d)

def child (d : Nat) (s : Node) (j : Nat) : Option Node :=
  let (p,v) := choice d j
  if p∈s.hand ∧ v≤p then some ⟨s.other,s.hand.erase p,s.score ^^^ v⟩ else none

theorem child_smaller (h : child d s j=some t) : t.size+1=s.size := by
  simp only [child,choice] at h
  split at h
  next hp => cases h; have e := (pick_erase hp.1).length; dsimp [Node.size]; omega
  next => contradiction

def Bounded (d : Nat) (s : Node) := Small d s.hand ∧ Small d s.other ∧ s.score<2^d

theorem child_bounded (h : child d s j=some t) (hs : Bounded d s) : Bounded d t := by
  simp only [child,choice] at h
  split at h
  next hp =>
    cases h
    exact ⟨hs.2.1,(small_pick hs.1 (pick_erase hp.1)).2,
      Nat.xor_lt_two_pow hs.2.2 (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  next => contradiction

theorem enumerate_child (h : Bounded d s) (p v : Nat) (hp : p∈s.hand) (hv : v≤p) :
    ∃ j<full d, child d s j=some ⟨s.other,s.hand.erase p,s.score ^^^ v⟩ := by
  have hsmall := h.1 p hp
  have vv : v<2^d := by omega
  let j := 2^d*p+v
  have ej : choice d j=(p,v) := by
    simp [j,choice,Nat.mul_add_div (Nat.two_pow_pos d),Nat.mul_add_mod,Nat.div_eq_of_lt vv,Nat.mod_eq_of_lt vv]
  have len : j<full d := by
    have eq : 2*d=d+d := by omega
    rw [full,eq,Nat.pow_add]
    have l := Nat.mul_le_mul_left (2^d) (show p+1≤2^d by omega)
    rw [Nat.mul_succ] at l
    dsimp [j]; omega
  exact ⟨j,len,by simp [child,ej,hp,hv]⟩

/-- Partial existential search of slots below j, at a node with k plies of fuel. -/
def result (d k : Nat) (s : Node) (j : Nat) : Bool :=
  if k=0 ∨ s.hand=[] then decide (0<s.score) else
    (List.range j).any (fun index => match child d s index with
      | none => false | some t => !Answer (k-1) t)

theorem full_result (h : Bounded d s) (k : Nat) : result d k s (full d)=Answer k s := by
  cases k with
  | zero => simp [result,Answer]
  | succ k =>
    by_cases emp : s.hand=[]
    · simp [result,Answer,emp]
    · simp only [result,Answer,Nat.succ_ne_zero,false_or,emp,if_false,Nat.add_sub_cancel]
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true,List.mem_range,any_spec]
      constructor
      · rintro ⟨j,_,ok⟩
        simp only [child,choice] at ok
        by_cases hv : j/2^d∈s.hand ∧ j%2^d≤j/2^d
        · simp only [if_pos hv] at ok; exact ⟨_,hv.1,_,hv.2,ok⟩
        · simp [hv] at ok
      · rintro ⟨p,hp,v,hv,ok⟩
        obtain ⟨j,lt,he⟩ := enumerate_child h p v hp hv
        exact ⟨j,lt,by simpa [he] using ok⟩

theorem result_succ (k : Nat) (s : Node) (j : Nat) (hk : k≠0) (hm : s.hand≠[]) :
    result d k s (j+1) = (result d k s j || (match child d s j with
      | none => false | some t => !Answer (k-1) t)) := by
  simp [result,hk,hm,List.range_succ,List.any_append]

structure Frame where
  node : Node
  slots : Nat
deriving DecidableEq

inductive Control where
  | visit (f : Frame)
  | ret (b : Bool)
deriving DecidableEq

abbrev State := Control × List Frame

/-- Deterministic depth-first search. Scanning the next sibling replaces the current frame. -/
def step (d : Nat) : State → State
  | (.ret b,[]) => (.ret b,[])
  | (.ret b,f::fs) => if b then (.visit f,fs) else (.ret true,fs)
  | (.visit ⟨s,j⟩,fs) =>
    if s.hand=[] then (.ret (decide (0<s.score)),fs) else
    match j with
    | 0 => (.ret false,fs)
    | j+1 => match child d s j with
      | none => (.visit ⟨s,j⟩,fs)
      | some t => (.visit ⟨t,full d⟩,⟨s,j⟩::fs)

inductive Steps (d : Nat) : State → State → Prop
  | refl (s) : Steps d s s
  | next {s t} : Steps d (step d s) t → Steps d s t

theorem steps_trans (a : Steps d s t) (b : Steps d t v) : Steps d s v := by
  induction a with
  | refl => exact b
  | next _ ih => exact .next (ih b)

theorem run (d : Nat) (s : Node) (j : Nat) (hs : Bounded d s) (fs : List Frame) :
    Steps d (.visit ⟨s,j⟩,fs) (.ret (result d s.size s j),fs) := by
  by_cases emp : s.hand=[]
  · apply Steps.next; simp [step,emp,result]; exact .refl _
  · have nz : s.size≠0 := by
      have hn : s.hand.length ≠ 0 := fun h => emp (List.length_eq_zero_iff.1 h)
      dsimp [Node.size]; omega
    cases j with
    | zero => apply Steps.next; simp [step,emp,result,nz]; exact .refl _
    | succ j =>
      rw [result_succ _ _ _ nz emp]
      cases hc : child d s j with
      | none =>
        apply Steps.next
        simpa [step,emp,hc] using run d s j hs fs
      | some t =>
        have len := child_smaller hc
        have eq : s.size-1=t.size := by omega
        rw [eq]
        apply Steps.next
        simp only [step,emp,if_false,hc]
        have reach := run d t (full d) (child_bounded hc hs) (⟨s,j⟩::fs)
        rw [full_result (child_bounded hc hs)] at reach
        apply steps_trans reach
        cases he : Answer t.size t
        · apply Steps.next; simp [step,he]; exact .refl _
        · apply Steps.next; simpa [step,he] using run d s j hs fs
termination_by (s.size,j)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

end GardenSearch

/-! ## Space -/

namespace GardenSearch
open SuitedGame GardenFormula NormalGarden BareWrapper

def pending : State → List Frame
  | (.visit f,fs) => f::fs
  | (.ret _,fs) => fs

inductive StackOK (d n : Nat) : List Frame → Prop
  | nil : StackOK d n []
  | push {s j fs} : Bounded d s → j≤full d → s.size+fs.length≤n →
      StackOK d n fs → StackOK d n (⟨s,j⟩::fs)

theorem step_ok (h : StackOK d n (pending state)) : StackOK d n (pending (step d state)) := by
  rcases state with ⟨c,fs⟩
  cases c with
  | ret b =>
    cases fs with
    | nil => exact h
    | cons f fs => cases b; cases h with | push _ _ _ tail => exact tail
                   exact h
  | visit f =>
    rcases f with ⟨s,j⟩
    cases h with
    | push bound slots size tail =>
      by_cases emp : s.hand=[]
      · simpa [step,emp,pending] using tail
      · cases j with
        | zero => simpa [step,emp,pending] using tail
        | succ j =>
          cases hc : child d s j with
          | none =>
            simpa [step,pending,emp,hc] using StackOK.push bound (show j≤full d by omega) size tail
          | some t =>
            have lt := child_smaller hc
            have rest := StackOK.push bound (show j≤full d by omega) size tail
            have sz : t.size + (⟨s,j⟩::fs : List Frame).length ≤ n := by simp only [List.length_cons]; omega
            simpa [step,pending,emp,hc] using StackOK.push (child_bounded hc bound) (Nat.le_refl _) sz rest

theorem steps_ok (h : Steps d a b) (h0 : StackOK d n (pending a)) : StackOK d n (pending b) := by
  induction h with
  | refl => exact h0
  | next _ ih => exact ih (step_ok h0)

def writeWord : Nat → Nat → List Bool
  | 0,_ => []
  | k+1,x => decide (x%2=1) :: writeWord k (x/2)

def readWord : Nat → List Bool → Nat × List Bool
  | 0,bs => (0,bs)
  | _+1,[] => (0,[])
  | k+1,b::bs => let r := readWord k bs; ((if b then 1 else 0)+2*r.1,r.2)

theorem word_roundtrip (hx : x<2^d) (bs : List Bool) :
    readWord d (writeWord d x ++ bs)=(x,bs) := by
  induction d generalizing x with
  | zero => have z : x=0 := by simp at hx; omega
            simp [writeWord,readWord,z]
  | succ d ih =>
    rw [Nat.pow_succ] at hx
    simp only [writeWord,List.cons_append,readWord,ih (by omega : x/2<2^d)]
    split <;> simp_all <;> omega

theorem word_size (d x) : (writeWord d x).length=d := by
  induction d generalizing x <;> simp_all [writeWord]

def writeList (d : Nat) : List Nat → List Bool
  | [] => [false]
  | x::xs => true::(writeWord d x ++ writeList d xs)

def readList (d : Nat) : Nat → List Bool → List Nat × List Bool
  | _,false::bs => ([],bs)
  | k+1,true::bs =>
    let (x,tail) := readWord d bs
    let (xs,rest) := readList d k tail
    (x::xs,rest)
  | _,_ => ([],[])

theorem list_roundtrip (small : Small d xs) (hn : xs.length≤n) (bs : List Bool) :
    readList d n (writeList d xs ++ bs) = (xs,bs) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [writeList,List.cons_append,readList,List.append_assoc,
        word_roundtrip (small_cons small).1,ih (small_cons small).2 (by simp_all : xs.length≤n)]

theorem list_size (d : Nat) (xs : List Nat) : (writeList d xs).length = (d+1)*xs.length+1 := by
  induction xs with
  | nil => simp [writeList]
  | cons x xs ih =>
    simp only [writeList,List.length_cons,List.length_append,word_size,ih,Nat.mul_succ]; omega

def writeFrame (d : Nat) (f : Frame) :=
  writeList d f.node.hand ++ writeList d f.node.other ++ writeWord d f.node.score ++ writeWord (2*d+1) f.slots

def readFrame (d n : Nat) (bs : List Bool) : Frame × List Bool :=
  let (hand,r) := readList d n bs
  let (other,r) := readList d n r
  let (score,r) := readWord d r
  let (slots,r) := readWord (2*d+1) r
  (⟨⟨hand,other,score⟩,slots⟩,r)

theorem frame_roundtrip (h : Bounded d f.node) (hj : f.slots≤full d) (hn : f.node.size≤n) (bs : List Bool) :
    readFrame d n (writeFrame d f++bs)=(f,bs) := by
  have h1 : f.slots<2^(2*d+1) := by rw [Nat.pow_succ]; dsimp [full] at hj; have := Nat.two_pow_pos (2*d); omega
  dsimp [Node.size] at hn
  simp [readFrame,writeFrame,List.append_assoc,list_roundtrip h.1 (by omega : f.node.hand.length≤n),
    list_roundtrip h.2.1 (by omega : f.node.other.length≤n),word_roundtrip h.2.2,word_roundtrip h1]

def writeStack (d : Nat) : List Frame → List Bool
  | [] => [false]
  | f::fs => true::(writeFrame d f ++ writeStack d fs)

def readStack (d n : Nat) : Nat → List Bool → List Frame
  | k+1,true::bs => let (f,r) := readFrame d n bs; f::readStack d n k r
  | _,_ => []

theorem stack_roundtrip (ok : StackOK d n fs) (hk : fs.length≤k) :
    readStack d n k (writeStack d fs)=fs := by
  induction ok generalizing k with
  | nil => cases k <;> rfl
  | @push s j fs small hj size _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [writeStack,readStack,frame_roundtrip (f:=⟨s,j⟩) small hj (by omega : s.size≤n),
        ih (by simp_all : fs.length≤k)]

def writeState (d : Nat) : State → List Bool
  | (.visit f,fs) => false::writeStack d (f::fs)
  | (.ret b,fs) => true::b::writeStack d fs

def readState (d n : Nat) : List Bool → State
  | false::bs => match readStack d n (n+1) bs with
    | f::fs => (.visit f,fs) | [] => (.ret false,[])
  | true::b::bs => (.ret b,readStack d n (n+1) bs)
  | _ => (.ret false,[])

theorem stack_len (ok : StackOK d n fs) : fs.length≤n+1 := by
  cases ok with
  | nil => simp
  | push _ _ le _ => simp; omega

theorem state_roundtrip (bound : StackOK d n (pending c)) : readState d n (writeState d c)=c := by
  rcases c with ⟨ctl,fs⟩
  cases ctl with
  | ret b => change StackOK d n fs at bound; simp only [writeState,readState,stack_roundtrip bound (stack_len bound)]
  | visit f => change StackOK d n (f::fs) at bound; simp only [writeState,readState,stack_roundtrip bound (stack_len bound)]

def spaceBound (n d : Nat) := 3+(n+1)*((d+1)*n+3*d+4)

theorem state_size (bound : StackOK d n (pending c)) : (writeState d c).length≤spaceBound n d := by
  have size (fs : List Frame) (ok : StackOK d n fs) :
      (writeStack d fs).length ≤ fs.length*((d+1)*n+3*d+4)+1 := by
    induction ok with
    | nil => simp [writeStack]
    | @push s j fs _ _ hs _ ih =>
      have e := Nat.mul_le_mul_left (d+1) (show s.size ≤ n by omega)
      simp only [Node.size,Nat.mul_add] at e
      simp only [writeStack,writeFrame,List.length_cons,List.length_append,word_size,list_size]
      rw [Nat.succ_mul fs.length]
      omega
  have b := Nat.mul_le_mul_right ((d+1)*n+3*d+4) (stack_len bound)
  have h := size _ bound
  rcases c with ⟨ctl,fs⟩
  cases ctl <;> simp only [pending,writeState,List.length_cons,spaceBound] at * <;> omega

theorem search_space (s : Node) (hs : Bounded d s) :
    let start : State := (.visit ⟨s,full d⟩,[])
    Steps d start (.ret (Answer s.size s),[]) ∧
    ∀ c, Steps d start c →
      readState d s.size (writeState d c)=c ∧ (writeState d c).length≤spaceBound s.size d := by
  dsimp only
  constructor
  · have h := run d s (full d) hs []
    rwa [full_result hs] at h
  · intro c reach
    have bound := steps_ok reach (StackOK.push hs (Nat.le_refl _) (Nat.le_refl _) StackOK.nil)
    exact ⟨state_roundtrip bound,state_size bound⟩

end GardenSearch

/-! ## SpaceResult -/

namespace GardenSearch
open SuitedGame GardenFormula NormalGarden BareWrapper

def bitlen (v : Nat) := v.log2+1

/-- Bit budget for a simple self-delimiting list representation. Each positive-width word
    uses its binary digits and a unary length prefix. Three list lengths can be separated
    by a marker. The larger quantity below also bounds the number of list entries. -/
def inputSize (s : Position) := 3+((s.opposite++s.own++s.heaps).map (fun v => 2*bitlen v+2)).sum

def inputWidth (s : Position) := ((s.opposite++s.own++s.heaps).map bitlen).foldr max 1

private theorem foldMaxMem (ls : List Nat) (h : v∈ls) : v≤ls.foldr max 1 := by
  induction ls with
  | nil => cases h
  | cons a ls ih =>
    rcases List.mem_cons.1 h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem frame_params (s : Position) :
    inputWidth s≤inputSize s ∧ s.opposite.length+s.own.length≤inputSize s := by
  have bound (ls : List Nat) : (ls.map bitlen).foldr max 1 ≤ 1+(ls.map (fun v => 2*bitlen v+2)).sum ∧
      ls.length≤(ls.map (fun v => 2*bitlen v+2)).sum := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons,List.foldr_cons,List.sum_cons,List.length_cons]; omega
  have hh := bound (s.opposite++s.own++s.heaps)
  simp only [List.length_append] at hh
  unfold inputWidth inputSize; omega

private theorem word_fit (s : Position) {p} (h : p∈s.opposite++s.own++s.heaps) : p<2^(inputWidth s) := by
  have mm := List.mem_map_of_mem (f:=bitlen) h
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (foldMaxMem _ mm))

private theorem nim_fit (small : Small d xs) : nim xs<2^d := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons p ps ih => exact Nat.xor_lt_two_pow (small_cons small).1 (ih (small_cons small).2)

def rootNode (s : Position) : Node := ⟨(prune s.opposite s.own).1,(prune s.opposite s.own).2,nim s.heaps⟩

theorem root_bounds (s : Position) : Bounded (inputWidth s) (rootNode s) ∧ (rootNode s).size≤inputSize s := by
  obtain ⟨_,fs,pa,pb⟩ := prune_spec s.opposite s.own
  have la := pa.length_eq
  have lb := pb.length_eq
  simp only [List.length_append] at la lb
  have size := (frame_params s).2
  refine ⟨⟨?_,?_,?_⟩,by dsimp [rootNode,Node.size]; omega⟩
  · intro a ha
    exact word_fit s (by simp only [List.mem_append]; exact Or.inl (Or.inl (pa.mem_iff.2 (List.mem_append_left _ ha))))
  · intro a ha
    exact word_fit s (by simp only [List.mem_append]; exact Or.inl (Or.inr (pb.mem_iff.2 (List.mem_append_left _ ha))))
  · apply nim_fit
    intro v hv
    exact word_fit s (List.mem_append_right _ hv)

def init (d : Nat) (s : Position) : State :=
  let r := rootNode s
  if r.hand.length<r.other.length then (.ret true,[])
  else if r.other.length+1<r.hand.length then (.ret false,[])
  else (.visit ⟨r,full d⟩,[])

private theorem main_answer (s : Position)
    (le : (rootNode s).other.length≤(rootNode s).hand.length)
    (lt : (rootNode s).hand.length≤(rootNode s).other.length+1) :
    Answer (rootNode s).size (rootNode s)=solve s := by
  rcases s with ⟨ps,bs,hs⟩
  unfold solve rootNode at *
  dsimp only at *
  generalize he : prune ps bs=pair at *
  rcases pair with ⟨a,b⟩
  dsimp only [Node.size] at *
  rw [if_neg (by omega)]
  split
  next eq =>
    have e : a.length+b.length=2*a.length := by omega
    rw [e]
    exact answer_two _ _ _ _ rfl eq.symm
  next ne =>
    have eq : a.length=b.length+1 := by omega
    have neA : a ≠ [] := by intro h; subst a; simp at eq
    rw [if_pos eq,show a.length+b.length=2*b.length+1 by omega, Answer]
    simp only [neA,if_false]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
    apply exists_congr; intro p
    apply and_congr_right; intro hp
    apply exists_congr; intro v
    apply and_congr_right; intro _
    have l := (pick_erase hp).length
    rw [answer_two _ _ _ _ rfl (by omega),Nat.xor_comm]

/-- The full solver halts with the normal-play outcome. Every reachable stack configuration
    has a decodable bitstring of length at most a fixed cubic in the binary input size. -/
theorem unit_space (s : Position) :
    let d := inputWidth s
    let n := inputSize s
    let start := init d s
    (Steps d start (.ret (solve s),[]) ∧ (solve s=true ↔ Win s)) ∧
      ∀ c, Steps d start c →
        readState d n (writeState d c)=c ∧ (writeState d c).length ≤ spaceBound n n := by
  dsimp only
  have startOK : StackOK (inputWidth s) (inputSize s) (pending (init (inputWidth s) s)) := by
    simp only [init]
    split
    · exact .nil
    · split
      · exact .nil
      · exact .push (root_bounds s).1 (Nat.le_refl _) (root_bounds s).2 .nil
  refine ⟨⟨?_,solve_correct s⟩,?_⟩
  · simp only [init]
    split
    next lt =>
      have eq : solve s=true := by unfold solve; exact if_pos lt
      rw [eq]; exact .refl _
    next ge =>
      split
      next lt =>
        have eq : solve s=false := by
          unfold solve
          dsimp [rootNode] at lt ge
          simp only [ge,if_false,show (prune s.opposite s.own).1.length≠(prune s.opposite s.own).2.length by omega,
            show (prune s.opposite s.own).1.length≠(prune s.opposite s.own).2.length+1 by omega]
        rw [eq]; exact .refl _
      next near =>
        have h := (search_space (rootNode s) (root_bounds s).1).1
        rwa [main_answer s (by omega) (by omega)] at h
  · intro c reach
    have h := steps_ok reach startOK
    have b := state_size h
    have le := (frame_params s).1
    have e := Nat.mul_le_mul_right (inputSize s) (Nat.succ_le_succ le)
    change (inputWidth s+1)*inputSize s ≤ (inputSize s+1)*inputSize s at e
    have scaled := Nat.mul_le_mul_left (inputSize s+1)
      (show (inputWidth s+1)*inputSize s+3*inputWidth s+4 ≤
        (inputSize s+1)*inputSize s+3*inputSize s+4 by omega)
    exact ⟨state_roundtrip h,by dsimp [spaceBound] at *; omega⟩

end GardenSearch

/-! ## Outcome -/

namespace Hackengarden
open GardenFormula NormalGarden XorBounds SuitedGame BareWrapper VariableGates

private theorem same_index (I : Instance) (a : Act) (h : Valid I a) : masks I true a ≤ masks I false a := by
  have dec := decreasing I (fun _ => true) a h 0
  have e : reply (fun _ => true) a=a := by cases a <;> simp [reply]
  rw [e,update,upper_zero] at dec
  exact (lower_eq_zero_iff _ _).1 (by omega)

private theorem physical_pair (I : Instance) {p : Nat} (hp : p∈baseA I) :
    ∃ q∈baseB I,p<q := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 ha
  have valid := (card_valid I s).1 hs
  have h := same_index I s valid
  refine ⟨2*(card I false s).mask+1, List.mem_map_of_mem (List.mem_map_of_mem hs),?_⟩
  simp only [Card.mask,card,Nat.mod_eq_of_lt (masks_fit I true s valid),
    Nat.mod_eq_of_lt (masks_fit I false s valid),block]
  omega

theorem right_wins (I : Instance) (nonempty : 0<I.n ∨ 0<I.c) :
    Win ⟨blue I,red I,[]⟩ := by
  have haveCard : ∃ p,p∈baseA I := by
    have ha : ∃ a, Valid I a := by
      rcases nonempty with hn|hc
      · cases kind : I.univ 0
        · exact ⟨.ex 0,hn,kind⟩
        · exact ⟨.opening 0,hn,kind⟩
      · exact ⟨.clause 0,hc⟩
    obtain ⟨a,ha⟩ := ha
    exact ⟨_,List.mem_map_of_mem (List.mem_map_of_mem ((card_valid I a).2 ha))⟩
  have cover (p : Nat) (hp : p∈red I) : ∃ q∈blue I,p<q := by
    rcases List.mem_cons.1 hp with rfl|hp
    · obtain ⟨p',h'⟩ := haveCard
      obtain ⟨q,hq,_⟩ := physical_pair I h'
      exact ⟨_,.tail 0 (List.mem_map_of_mem (f:=(2^(field I)+·)) hq),by
        change seed I<2^(field I)+q; have h := small_seed I; omega⟩
    · obtain ⟨p',hp',rfl⟩ := List.mem_map.1 hp
      obtain ⟨q,hq,gt⟩ := physical_pair I hp'
      exact ⟨_,.tail 0 (List.mem_map_of_mem (f:=(2^(field I)+·)) hq),by dsimp; omega⟩
  have top (a : Nat) (ls : List Nat) : ∃ q∈a::ls, ∀ p∈a::ls,p≤q := by
    induction ls generalizing a with
    | nil => simp
    | cons p ls ih =>
      obtain ⟨q,hq,big⟩ := ih p
      by_cases cmp : a≤q
      · exact ⟨q,.tail _ hq,fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ cmp) (big b)⟩
      · exact ⟨a,.head _,fun b hb => (List.mem_cons.1 hb).elim (fun e => by omega) (fun e => Nat.le_trans (big b e) (by omega))⟩
  obtain ⟨q,hq,largest⟩ := top 0 (liftHand (field I) (baseB I))
  apply cuts_win (tall_cuts q hq _ (balanced I).symm _) (balanced I).symm
  intro p hp
  obtain ⟨b,hb,h⟩ := cover p hp
  exact Nat.lt_of_lt_of_le h (largest b hb)

end Hackengarden

/-! ## BinaryEncoder -/

namespace Hackengarden
open GardenFormula XorBounds VariableGates SuitedGame

/-- All coordinates in a payload are small integers. Clause coordinates inspect
    a single cell of the signed incidence matrix. -/
def payloadDigit (I : Instance) (atk : Bool) (a : Act) (j : Nat) : Bool :=
  let capDigit (k : Nat) (low : Bool) := if j<k then low else decide (j<width I.n)
  match a with
  | .clause c => decide (j<width I.n) && !allowed I c j
  | .ex i | .closing i =>
    capDigit (3*i+3) (decide (j=(if atk then 3*i else 3*i+2)))
  | .opening i =>
    if atk then capDigit (3*i+4) (decide (j=3*i+2) || decide (j=3*i+1))
    else capDigit (3*i+3) (decide (j=3*i+1))

private theorem cap_digit (k d p j : Nat) (hk : k≤d) (hp : p<2^k) :
    (cap k (d-k) p).testBit j =
    (if j<k then p.testBit j else decide (j<d)) := by
  rw [cap,block,Nat.testBit_two_pow_mul_add _ hp,Nat.testBit_two_pow_sub_one]
  split
  · rfl
  · apply decide_eq_decide.mpr; omega

private theorem one_digit (j : Nat) : Nat.testBit 1 j = decide (j=0) := by
  simpa [eq_comm] using (Nat.testBit_two_pow (n:=0) (m:=j))

private theorem tf_bits (i j : Nat) : (T i+F i).testBit j =
    (decide (j=3*i+2) || decide (j=3*i+1)) := by
  have hi : F i<2^(3*i+2) := by rw [←T_pow]; have h := scale i; omega
  rw [T_pow,show 2^(3*i+2)+F i=2^(3*i+2)*1+F i by simp,
    Nat.testBit_two_pow_mul_add _ hi]
  by_cases eq : j = 3*i+2
  · subst j; simp
  · by_cases lt : j<3*i+2
    · simp [lt,eq,F,Nat.testBit_two_pow,eq_comm]
    · have h : j≠3*i+1 := by omega
      have ne : j-(3*i+2)≠0 := by omega
      simp [lt,eq,h,ne,one_digit]

theorem payload_digit_correct (I : Instance) (a : Act) (h : Valid I a) (atk : Bool) (j : Nat) :
    payloadDigit I atk a j = (masks I atk a).testBit j := by
  cases a with
  | clause c => simp [payloadDigit,masks,clauseMask,bits_spec]
  | ex i | opening i | closing i =>
    have hi := h.1
    have sc := scale i
    have h3 := S_pow i
    have h4 : 2^(3*i+4)=2*S i := by rw [Nat.pow_succ,← S_pow]; omega
    cases atk <;> simp only [masks,payloadDigit,Bool.false_eq_true,if_false,if_true] <;>
      rw [cap_digit _ _ _ _ (by dsimp [width]; omega) (by omega)] <;>
      first | simp only [tf_bits] | skip <;> simp [K,F,T_pow,Nat.testBit_two_pow,eq_comm]

def baseMask (I : Instance) (atk : Bool) (a : Act) :=
  2*(card I atk a).mask + (if atk then 0 else 1)

/-- Binary digits of the wrapper's high card, still in height-minus-one convention. -/
def highDigit (I : Instance) (atk : Bool) (a : Act) (j : Nat) : Bool :=
  if j≥field I then decide (j=field I)
  else if j=0 then !atk
  else if j-1<width I.n then payloadDigit I atk a (j-1)
  else decide (j-1-width I.n=a.suit+1)

theorem high_digit_correct (I : Instance) (atk : Bool) (a : Act) (hw : Valid I a) (j : Nat) :
    highDigit I atk a j=(2^(field I)+baseMask I atk a).testBit j := by
  have small : baseMask I atk a<2^(field I) := by
    have h := physical_bound I hw atk; cases atk <;> simp [baseMask] <;> omega
  rw [show 2^(field I)+baseMask I atk a=2^(field I)*1+baseMask I atk a by simp,
    Nat.testBit_two_pow_mul_add _ small]
  by_cases high : field I≤j
  · have hl : ¬j<field I := by omega
    simp [highDigit,high,hl,one_digit,show j-field I=0 ↔ j=field I by omega]
  · have hl : j<field I := by omega
    simp only [highDigit,high,if_false,hl,if_true]
    let v := if atk then 0 else 1
    have hv : v<2^1 := by cases atk <;> decide +revert
    change _ = (2^1*(card I atk a).mask+v).testBit j
    rw [Nat.testBit_two_pow_mul_add _ hv]
    by_cases zero : j=0
    · subst j; cases atk <;> simp [v]
    · have ne : ¬j<1 := by omega
      simp only [zero,ne,if_false,Card.mask,block,Nat.testBit_two_pow_mul_add _ (card I atk a).payload.isLt]
      by_cases lo : j-1<width I.n
      · simp [lo,card,Nat.mod_eq_of_lt (masks_fit I atk a hw),payload_digit_correct I a hw]
      · simp [lo,card,tag,Nat.testBit_two_pow,eq_comm]

/-- Explicit binary output. Adding one converts each emitted cut mask to the physical height. -/
def digits (w : Nat) (f : Nat → Bool) := (List.range w).map f

def increment : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::increment bs

def readNat : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*readNat bs

theorem inc_value (bs : List Bool) : readNat (increment bs)=readNat bs+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [increment,readNat,ih] <;> omega

theorem digits_value (w : Nat) (x : Nat) (hx : x<2^w) :
    readNat (digits w (x.testBit ·))=x := by
  induction w generalizing x with
  | zero => have z : x=0 := by simp at hx; omega
            simp [digits,readNat,z]
  | succ w ih =>
    rw [Nat.pow_succ] at hx
    have he : ((List.range w).map Nat.succ).map (x.testBit ·) =
        (List.range w).map ((x/2).testBit ·) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro i _
      exact (Nat.testBit_div_two_pow (n:=1) x i).symm
    rw [digits,List.range_succ_eq_map]; simp only [List.map_cons,he,readNat]
    rw [←digits,ih _ (by omega),Nat.testBit_zero]
    split <;> simp_all <;> omega

def flowerWord (I : Instance) (atk : Bool) (a : Act) :=
  increment (digits (field I+1) (highDigit I atk a))

theorem flowerWord_correct (I : Instance) (atk : Bool) (a : Act) (hv : Valid I a) :
    readNat (flowerWord I atk a) = 2^(field I)+baseMask I atk a+1 := by
  have hs := physical_bound I hv atk
  unfold flowerWord; rw [inc_value]
  have eq : highDigit I atk a = ((2^(field I)+baseMask I atk a).testBit ·) :=
    funext (high_digit_correct I atk a hv)
  rw [eq,digits_value]
  rw [Nat.pow_succ]
  cases atk <;> simp_all [baseMask] <;> omega

end Hackengarden

/-! ## Wires -/

namespace Hackengarden
open GardenFormula BareWrapper

/-- A wire in the generator is a constant, a possible polarity of one input
    quantifier, or the absence of one literal in the finite input table. -/
inductive Wire where
  | constant (b : Bool)
  | quant (i : Nat) (b : Bool)
  | noLiteral (c i : Nat) (b : Bool)
deriving DecidableEq, Repr

def Wire.eval (I : Instance) : Wire → Bool
  | .constant b => b
  | .quant i b => decide (I.univ i=b)
  | .noLiteral c i b => decide (I.literal c i ≠ some b)

def shape (n c : Nat) : Instance := ⟨n,c,fun _ => false,fun _ _ => none⟩

def digitWire (n c : Nat) (atk : Bool) (a : Act) (j : Nat) : Wire :=
  match a with
  | .clause t =>
    if 0<j ∧ j-1<width n ∧ j<field (shape n c) then
      if (j-1)%3=1 then .noLiteral t ((j-1)/3) false
      else if (j-1)%3=2 then .noLiteral t ((j-1)/3) true else .constant true
    else .constant (highDigit (shape n c) atk a j)
  | _ => .constant (highDigit (shape n c) atk a j)

theorem digitWire_correct (I : Instance) (atk : Bool) (a : Act) (j : Nat) :
    (digitWire I.n I.c atk a j).eval I=highDigit I atk a j := by
  cases a with
  | ex | opening | closing => rfl
  | clause c =>
    by_cases top : field I≤j
    · have same : field (shape I.n I.c)=field I := rfl
      simp [digitWire,highDigit,same,show ¬j<field I by omega,top,Wire.eval]
    · have jsmall : j<field I := by omega
      by_cases z : j=0
      · subst j; simp [digitWire,highDigit,field,shape,Wire.eval]
      · by_cases lo : j-1<width I.n
        · have hi : 0<j := by omega
          change (if _ then _ else _ : Wire).eval I = _
          rw [if_pos (show 0<j ∧ j-1<width I.n ∧ j<field (shape I.n I.c) from ⟨hi,lo,jsmall⟩)]
          simp only [highDigit,top,if_false,z,lo,if_true,payloadDigit,decide_true,Bool.true_and,allowed]
          by_cases a : (j-1)%3=1 <;> by_cases b : (j-1)%3=2 <;> simp_all [Wire.eval]
        · simp only [digitWire,highDigit,show field (shape I.n I.c)=field I from rfl,
            lo,false_and,and_false,if_false,top,z,Wire.eval]
          simp [shape,field] at *; omega

def enabled : Act → Wire
  | .ex i => .quant i false
  | .opening i | .closing i => .quant i true
  | .clause _ => .constant true

def candidates (n c : Nat) := (List.range n).flatMap (fun i => [Act.ex i,.opening i,.closing i]) ++
  (List.range c).map Act.clause

private theorem constant_sum (xs : List α) (v : Nat) : (xs.map (fun _ => v)).sum = xs.length*v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]; omega

theorem candidates_len (n c : Nat) : (candidates n c).length=3*n+c := by
  simp [candidates,Nat.mul_comm,constant_sum]

theorem select_candidates (I : Instance) :
    (candidates I.n I.c).filter (fun a => (enabled a).eval I)=cards I := by
  have h (ls : List Nat) : (ls.flatMap (fun i => [Act.ex i,.opening i,.closing i])).filter
      (fun a => (enabled a).eval I)=ls.flatMap (varCards I) := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.filter_append,ih]
      cases e : I.univ i <;> simp [varCards,enabled,Wire.eval,e]
  unfold candidates cards
  rw [List.filter_append,h]
  congr 1
  exact List.filter_eq_self.2 (fun a ha => by obtain ⟨_,_,rfl⟩ := List.mem_map.1 ha; rfl)

structure Slot where
  present : Wire
  digits : List Wire
deriving Repr

def buildSlots (n c : Nat) (atk : Bool) : List Slot :=
  let w := field (shape n c)+1
  let low := ⟨Wire.constant true,(List.range w).map (fun j => Wire.constant (atk && decide (j=3*n+1)))⟩
  low :: (candidates n c).map (fun a => ⟨enabled a,(List.range w).map (digitWire n c atk a)⟩)

def emit (I : Instance) (program : List Slot) := (program.filter (fun s => s.present.eval I)).map
  (fun s => increment (s.digits.map (Wire.eval I)))

private theorem emit_high (I : Instance) (atk : Bool) :
  (emit I ((buildSlots I.n I.c atk).tail)).map readNat =
    (cards I).map (fun a => 2^(field I)+baseMask I atk a+1) := by
  let candidate (a : Act) : Slot := ⟨enabled a,(List.range (field I+1)).map (digitWire I.n I.c atk a)⟩
  change (((candidates I.n I.c).map candidate).filter _ |>.map _).map readNat=_
  rw [List.filter_map, List.map_map,List.map_map]
  change ((candidates I.n I.c).filter (fun a => (enabled a).eval I)).map _=_
  rw [select_candidates]
  apply List.map_congr_left
  intro a ha
  simpa [candidate,flowerWord,digits,List.map_map,Function.comp_def,digitWire_correct] using
    flowerWord_correct I atk a ((card_valid I a).1 ha)

theorem emitted_heights (I : Instance) (atk : Bool) :
    (emit I (buildSlots I.n I.c atk)).map readNat = ((if atk then red I else blue I).map Nat.succ) := by
  let mask := if atk then seed I else 0
  have eqS : seed I=2^(3*I.n+1) := by simp [seed,K,Nat.pow_succ,Nat.mul_comm]
  have small : mask<2^(field I+1) := by
    have se := small_seed I
    have pos := Nat.two_pow_pos (field I)
    dsimp [mask]; split <;> rw [Nat.pow_succ] <;> omega
  have wb (j : Nat) : (atk && decide (j=3*I.n+1))=mask.testBit j := by
    cases atk <;> simp [mask,eqS,Nat.testBit_two_pow,eq_comm]
  have low : readNat (increment (digits (field I+1) (fun j => atk && decide (j=3*I.n+1))))=mask+1 := by
    rw [inc_value,show (fun j => atk && decide (j=3*I.n+1))=(mask.testBit ·) from funext wb,digits_value _ _ small]
  have all := emit_high I atk
  change _::(emit I ((buildSlots I.n I.c atk).tail)).map readNat=_
  rw [all]
  change readNat (increment (((List.range (field I+1)).map _).map (Wire.eval I)))::_=_
  simp only [List.map_map,Function.comp_def,Wire.eval] at *
  rw [show readNat (increment ((List.range (field I+1)).map (fun j => _)))=mask+1 from low]
  cases atk <;> simp [mask,red,blue,liftHand,baseA,baseB,attackCards,defenseCards,
    List.map_map,Function.comp_def,baseMask,Nat.add_assoc]

def wireCount (prog : List Slot) := (prog.map (fun s => s.digits.length+1)).sum

/-- Exact count of input tests and constants in either fixed-shape generator.
    Dimensions determine the entire program before the input bits are read. -/
theorem encoder_wires (n c : Nat) (atk : Bool) :
    wireCount (buildSlots n c atk)=(3*n+c+1)*(field (shape n c)+2) := by
  simp only [wireCount,buildSlots,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,List.length_map,List.length_range,constant_sum,candidates_len]; rw [Nat.succ_mul (3*n+c)]; exact Nat.add_comm _ _

end Hackengarden

/-! ## EncoderCost -/

namespace Hackengarden
open GardenFormula

structure Work (α : Type) where
  value : α
  ticks : Nat

/-- A sequential table access, including the final cell or list-end test. -/
def readCell : List α → Nat → Work (Option α)
  | [],_ => ⟨none,1⟩
  | a::_,0 => ⟨some a,1⟩
  | _::xs,i+1 => let r := readCell xs i; ⟨r.value,r.ticks+1⟩

theorem read_cell (xs : List α) (i : Nat) :
    (readCell xs i).value=xs[i]? ∧ (readCell xs i).ticks≤xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [readCell]
  | cons a xs ih => cases i with
    | zero => simp [readCell]
    | succ i => obtain ⟨v,t⟩ := ih i; simp [readCell,v]; omega

def formulaSize (f : QCNF) := 1+f.quantifiers.length+f.rows.length+(f.rows.map List.length).sum

private theorem row_length {ls : List (List α)} (r : List α) (h : r∈ls) : r.length≤(ls.map List.length).sum := by
  induction ls with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.1 h with rfl|ht
    · simp
    · have b := ih ht; simp only [List.map_cons,List.sum_cons]; omega

def readWire (f : QCNF) : Wire → Work Bool
  | .constant b => ⟨b,1⟩
  | .quant i b => let t := readCell f.quantifiers i; ⟨decide (t.value.getD false=b),t.ticks+1⟩
  | .noLiteral c i b =>
    let r := readCell f.rows c
    let t := readCell (r.value.getD []) i
    ⟨decide (t.value.getD none ≠ some b),r.ticks+t.ticks+1⟩

theorem read_wire (f : QCNF) (w : Wire) :
    (readWire f w).value=w.eval f.toInstance ∧ (readWire f w).ticks≤formulaSize f+3 := by
  cases w with
  | constant => simp [readWire,Wire.eval]
  | quant i b =>
    have q := read_cell f.quantifiers i
    simp [readWire,Wire.eval,QCNF.toInstance,q.1,formulaSize]; omega
  | noLiteral c i b =>
    have q := read_cell f.rows c
    have t := read_cell ((readCell f.rows c).value.getD []) i
    have len : ((readCell f.rows c).value.getD []).length≤(f.rows.map List.length).sum := by
      rw [q.1]
      cases e : f.rows[c]? with
      | none => simp
      | some r => exact row_length r (List.mem_of_getElem? e)
    refine ⟨?_,?_⟩
    · change decide ((readCell ((readCell f.rows c).value.getD []) i).value.getD none ≠ some b) = _
      rw [t.1,q.1]; rfl
    · dsimp only [readWire,formulaSize]; omega

def readDigits (f : QCNF) : List Wire → Work (List Bool)
  | [] => ⟨[],1⟩
  | a::as => let x := readWire f a; let t := readDigits f as
             ⟨x.value::t.value,x.ticks+t.ticks+2⟩

theorem read_digits (f : QCNF) (ws : List Wire) :
    (readDigits f ws).value=ws.map (Wire.eval f.toInstance) ∧
      (readDigits f ws).ticks≤1+ws.length*(formulaSize f+5) := by
  induction ws with
  | nil => simp [readDigits]
  | cons a ws ih =>
    have wa := read_wire f a
    simp only [readDigits,List.map_cons,List.length_cons,Nat.succ_mul,ih.1,wa.1,true_and]
    omega

def addOne : List Bool → Work (List Bool)
  | [] => ⟨[true],2⟩
  | false::xs => ⟨true::xs,2⟩
  | true::xs => let r := addOne xs; ⟨false::r.value,r.ticks+2⟩

theorem add_one (xs : List Bool) :
    (addOne xs).value=increment xs ∧ (addOne xs).ticks≤2*xs.length+2 ∧ (increment xs).length≤xs.length+1 := by
  induction xs with
  | nil => simp [addOne,increment]
  | cons b xs ih => cases b <;> simp [addOne,increment,ih.1] <;> omega

/-- Each tick is charged for a wire operation, sequential cell access, list
    construction or control step, or one carry step of binary increment. -/
def runBits (f : QCNF) : List Slot → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | s::ss =>
    let e := readWire f s.present
    let rest := runBits f ss
    if e.value then
      let digits := readDigits f s.digits
      let w := addOne digits.value
      ⟨w.value::rest.value,e.ticks+rest.ticks+digits.ticks+w.ticks+3⟩
    else ⟨rest.value,e.ticks+rest.ticks+2⟩

theorem run_bits (f : QCNF) (ss : List Slot) :
    (runBits f ss).value=emit f.toInstance ss ∧
      (runBits f ss).ticks ≤ 1+wireCount ss*(formulaSize f+10) := by
  induction ss with
  | nil => simp [runBits,emit,wireCount]
  | cons s ss ih =>
    have e := read_wire f s.present
    have w := read_digits f s.digits
    have a := add_one (readDigits f s.digits).value
    have l : (readDigits f s.digits).value.length=s.digits.length := by rw [w.1,List.length_map]
    have cnt : wireCount (s::ss)=s.digits.length+1+wireCount ss := rfl
    cases h : s.present.eval f.toInstance <;>
      simp only [runBits,e.1,h,Bool.false_eq_true,if_false,if_true,emit,List.filter_cons,h,List.map_cons,
        ih.1,a.1,w.1,List.length_map,true_and,cnt,Nat.add_mul,Nat.one_mul, Nat.mul_add] at *
    all_goals first | omega | exact ⟨congrArg (· :: _) a.1,by omega⟩

/-- Sequential evaluation from the finite prenex-CNF lists to the binary
    physical heights of either hand, including the final ripple carry. -/
theorem sequential_encoder (f : QCNF) (atk : Bool) :
    let n := f.quantifiers.length
    let c := f.rows.length
    let r := runBits f (buildSlots n c atk)
    r.value.map readNat = ((if atk then red f.toInstance else blue f.toInstance).map Nat.succ) ∧
    r.ticks ≤ 1+((3*n+c+1)*(5*n+2*c+8))*(formulaSize f+10) := by
  have h := run_bits f (buildSlots f.quantifiers.length f.rows.length atk)
  dsimp only
  refine ⟨h.1 ▸ emitted_heights f.toInstance atk,?_⟩
  rw [encoder_wires] at h
  have e : field (shape f.quantifiers.length f.rows.length)+2=5*f.quantifiers.length+2*f.rows.length+8 := by
    simp [field,shape,width]; omega
  rw [e] at h
  exact h.2

end Hackengarden

/-! ## DyadicGame -/

namespace DyadicGarden
open SuitedGame GardenFormula NormalGarden

/-- Positive blossom magnitudes are numbered in their ordinary order on a common
    dyadic grid. A move can remove the blossom (none), shrink it, or enlarge it. -/
structure Rules where
  down : Nat → Option Nat → Prop
  up : Nat → Nat → Prop
  birthday : Nat → Nat
  shrink : ∀ {a b}, down a (some b) → b<a ∧ birthday b<birthday a
  grow : ∀ {a b}, up a b → a<b ∧ birthday b<birthday a
  left_option : ∀ a, ∃ b, down a b
  between : ∀ {a b}, b<a →
    (∃ c, down a (some c) ∧ b≤c) ∨ (∃ c, up b c ∧ c≤a)

structure Flower where
  mask : Nat
  mag : Nat
deriving DecidableEq, Repr

structure Pos where
  op : List Flower
  ow : List Flower
  hs : List Nat
deriving DecidableEq

inductive Move (R : Rules) : Pos → Pos → Prop
  | bare {a b hs rs h v} : Pick h hs rs → v<h → Move R ⟨a,b,hs⟩ ⟨b,a,v::rs⟩
  | opp {a b hs rs f v} : Pick f a rs → v≤f.mask → Move R ⟨a,b,hs⟩ ⟨b,rs,v::hs⟩
  | own {a b hs rs f v} : Pick f b rs → v≤f.mask → Move R ⟨a,b,hs⟩ ⟨rs,a,v::hs⟩
  | fade {a b hs rs f} : Pick f b rs → R.down f.mag none →
      Move R ⟨a,b,hs⟩ ⟨rs,a,(f.mask+1)::hs⟩
  | shrink {a b hs rs f n} : Pick f b rs → R.down f.mag (some n) →
      Move R ⟨a,b,hs⟩ ⟨⟨f.mask,n⟩::rs,a,hs⟩
  | grow {a b hs rs f n} : Pick f a rs → R.up f.mag n →
      Move R ⟨a,b,hs⟩ ⟨b,⟨f.mask,n⟩::rs,hs⟩

def birthdays (R : Rules) (ls : List Flower) := (ls.map (fun f => R.birthday f.mag)).sum
def rank (R : Rules) (s : Pos) := (s.op.length+s.ow.length,(birthdays R s.op+birthdays R s.ow,s.hs.sum))

theorem pick_birth (R : Rules) (p : Pick f ls rs) : birthdays R ls=R.birthday f.mag+birthdays R rs :=
  pick_sum (pick_map (fun f : Flower => R.birthday f.mag) p)

theorem decreases (m : Move R s t) : Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) (rank R t) (rank R s) := by
  cases m with
  | opp p _ | own p _ | fade p _ =>
    have h := p.length
    apply Prod.Lex.left; dsimp; omega
  | bare p hv =>
    have hh := pick_sum p
    dsimp [rank]
    rw [Nat.add_comm (List.length _) (List.length _),Nat.add_comm (birthdays _ _) (birthdays _ _)]
    apply Prod.Lex.right; apply Prod.Lex.right; omega
  | shrink p h =>
    have a := p.length
    have b := pick_birth R p
    have lt := (R.shrink h).2
    dsimp only [rank,List.length_cons]
    rw [a,Nat.add_comm (_+1) (List.length _)]
    apply Prod.Lex.right; apply Prod.Lex.left
    simp only [birthdays,List.map_cons,List.sum_cons] at *; omega
  | grow p h =>
    have a := p.length
    have b := pick_birth R p
    have lt := (R.grow h).2
    dsimp only [rank,List.length_cons]
    rw [a,Nat.add_comm (List.length _) (_+1)]
    apply Prod.Lex.right; apply Prod.Lex.left
    simp only [birthdays,List.map_cons,List.sum_cons] at *; omega

def Win (R : Rules) (s : Pos) : Prop := ∃ t, ∃ _ : Move R s t, ¬Win R t
termination_by rank R s
decreasing_by exact decreases ‹_›

theorem win_iff (R : Rules) (s : Pos) : Win R s ↔ ∃ t, Move R s t ∧ ¬Win R t := by
  rw [Win]; simp only [exists_prop]

theorem lex3 {a b c : Nat × (Nat × Nat)}
    (p : Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) a b)
    (q : Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) b c) :
    Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) a c := by
  cases p with
  | left _ _ h => cases q <;> apply Prod.Lex.left <;> omega
  | right _ h =>
    cases q with
    | left _ _ h => exact .left _ _ h
    | right _ g => exact .right _ (lex_chain h g)

def stems (fs : List Flower) := nim (fs.map (fun f => f.mask+1))

theorem stems_pick (h : Pick f ls rs) : stems ls = (f.mask+1) ^^^ stems rs := nim_pick (pick_map (fun f : Flower => f.mask+1) h)

def colorClaim (R : Rules) (s : Pos) :=
  (s.op=[] → (nim s.hs ^^^ stems s.ow≠0 ∨ s.ow≠[]) → Win R s) ∧
  (s.ow=[] → nim s.hs ^^^ stems s.op=0 → ¬Win R s)

theorem one_color (R : Rules) (s : Pos) : colorClaim R s := by
  apply (invImage (rank R) Prod.instWellFoundedRelation).wf.induction s
  intro s ih
  rcases s with ⟨ops,owns,hs⟩
  constructor
  · intro e hn; change ops=[] at e; subst ops
    change nim hs ^^^ stems owns ≠ 0 ∨ owns≠[] at hn
    have finish (rs : List Flower) (bs : List Nat) (m : Move R ⟨[],owns,hs⟩ ⟨rs,[],bs⟩)
        (eq : nim bs ^^^ stems rs=0) : Win R ⟨[],owns,hs⟩ :=
      (win_iff _ _).2 ⟨_,m,(ih _ (decreases m)).2 rfl eq⟩
    by_cases eq : nim hs ^^^ stems owns=0
    · have ne := hn.resolve_left (by simp [eq])
      cases owns with
      | nil => contradiction
      | cons f fs =>
        obtain ⟨opt,move⟩ := R.left_option f.mag
        cases opt with
        | none =>
          apply finish _ _ (.fade (.head _) move)
          simpa [stems,nim,Nat.xor_assoc,xlc] using eq
        | some b =>
          apply finish _ _ (.shrink (.head _) move)
          exact eq
    · have diff := mt (xzero _ _).2 eq
      rcases Nat.lt_or_gt_of_ne diff with lt|lt
      · obtain ⟨p,ts,v,hp,hv,he⟩ := nim_target (owns.map (fun f : Flower => f.mask+1)) (nim hs) lt
        obtain ⟨f,rs,cut,rfl,rfl⟩ := pick_map_inv _ hp
        apply finish rs (v::hs) (.own cut (by omega))
        change (v ^^^ nim hs) ^^^ nim _=0; rw [xrc,he,Nat.xor_self]
      · obtain ⟨p,rs,v,hp,hv,he⟩ := nim_target hs (stems owns) lt
        apply finish _ _ (.bare hp hv); simp [nim,he]
  · intro e eq w; change owns=[] at e; subst owns
    change nim hs ^^^ stems ops=0 at eq
    obtain ⟨t,m,lose⟩ := (win_iff _ _).1 w
    apply lose
    apply (ih t (decreases m)).1
    · cases m with
      | bare | opp | grow => rfl
      | own p _ | shrink p _ | fade p _ => cases p
    · have eh := (xzero _ _).1 eq
      cases m with
      | own p _ | shrink p _ | fade p _ => cases p
      | grow p h => exact Or.inr (by simp)
      | @bare _ _ _ rs h v hp hv =>
        left; change (v ^^^ nim rs) ^^^ stems ops≠0
        rw [←eh,nim_pick hp,ne_eq,xzero]
        intro he; have e := congrArg (· ^^^ nim rs) he
        simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e; omega
      | @opp _ _ _ rs f v p hv =>
        left; change (v ^^^ nim hs) ^^^ stems rs≠0
        rw [xrc,eh,stems_pick p,ne_eq,xzero]; intro he
        have e := congrArg (· ^^^ stems rs) he
        simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e; omega

theorem more_wins (R : Rules) (s : Pos) (le : s.op.length<s.ow.length) : Win R s := by
  revert le; apply (invImage (rank R) Prod.instWellFoundedRelation).wf.induction s
  intro s ih ahead; rcases s with ⟨op,own,hs⟩; cases op with
  | nil =>
    apply (one_color _ _).1 rfl (Or.inr ?_)
    intro h; change own=[] at h; simp [h] at ahead
  | cons f fs =>
    have m : Move R ⟨f::fs,own,hs⟩ ⟨own,fs,0::hs⟩ := .opp (.head _) (Nat.zero_le _)
    apply (win_iff _ _).2 ⟨_,m,?_⟩
    intro w; obtain ⟨t,g,lose⟩ := (win_iff _ _).1 w
    apply lose (ih t (lex3 (decreases g) (decreases m)) ?_)
    dsimp only [List.length_cons] at ahead
    cases g with
    | bare => dsimp; omega
    | opp p _ | own p _ | fade p _ | grow p _ | shrink p _ => have e := p.length; dsimp; omega

end DyadicGarden

/-! ## DCancel -/

namespace DyadicGarden
open SuitedGame GardenFormula NormalGarden

/-- The larger position contains extra conjugate flowers and pairs of equal bare heaps. -/
structure Matching (s t : Pos) (flowers : List Flower) (twins : List Nat) : Prop where
  op : t.op.Perm (s.op++flowers)
  ow : t.ow.Perm (s.ow++flowers)
  hs : t.hs.Perm (s.hs++twins++twins)

def Pairs (s t : Pos) := ∃ fs js, Matching s t fs js

private theorem lift_move (h : Matching s t fs js) (m : Move R s u) :
    ∃ v, Move R t v ∧ Matching u v fs js := by
  rcases t with ⟨xo,yo,heaps⟩
  cases m with
  | bare p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.hs.symm (pick_append (pick_append p js) js)
    exact ⟨_,.bare pr hv,h.ow,h.op,eq.symm.cons _⟩
  | opp p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.op.symm (pick_append p fs)
    exact ⟨_,.opp pr hv,h.ow,eq.symm,h.hs.cons _⟩
  | own p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.ow.symm (pick_append p fs)
    exact ⟨_,.own pr hv,eq.symm,h.op,h.hs.cons _⟩

  | fade p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.ow.symm (pick_append p fs)
    exact ⟨_,.fade pr hv,eq.symm,h.op,h.hs.cons _⟩
  | shrink p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.ow.symm (pick_append p fs)
    exact ⟨_,.shrink pr hv,eq.symm.cons _,h.op,h.hs⟩
  | grow p hv =>
    obtain ⟨r,pr,eq⟩ := transport_pick h.op.symm (pick_append p fs)
    exact ⟨_,.grow pr hv,h.ow,eq.symm.cons _,h.hs⟩

private theorem project_move (h : Matching s t fs js) (m : Move R t u) :
    (∃ v, Move R s v ∧ Pairs v u) ∨ (∃ v, Move R u v ∧ Pairs s v) := by
  rcases s with ⟨so,sw,sh⟩
  cases m with
  | @opp xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.op hp
    rcases split_pick so fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.opp pa hv,fs,js,h.ow,pm,h.hs.cons _⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.ow.symm (append_pick sw pf)
      exact Or.inr ⟨_,.opp pb hv,fr,v::js,pm,pp.symm,((h.hs.cons v).cons v).trans (mirror_heaps _ _ _)⟩
  | @own xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.ow hp
    rcases split_pick sw fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.own pa hv,fs,js,pm,h.op,h.hs.cons _⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.op.symm (append_pick so pf)
      exact Or.inr ⟨_,.own pb hv,fr,v::js,pp.symm,pm,((h.hs.cons v).cons v).trans (mirror_heaps _ _ _)⟩
  | @fade xs ys hs rs f hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.ow hp
    rcases split_pick sw fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.fade pa hv,fs,js,pm,h.op,h.hs.cons _⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.op.symm (append_pick so pf)
      exact Or.inr ⟨_,.fade pb hv,fr,(f.mask+1)::js,pp.symm,pm,
        ((h.hs.cons _).cons _).trans (mirror_heaps _ _ _)⟩
  | @shrink xs ys hs rs f n hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.ow hp
    rcases split_pick sw fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.shrink pa hv,fs,js,pm.cons _,h.op,h.hs⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.op.symm (append_pick so pf)
      exact Or.inr ⟨_,.shrink pb hv,⟨f.mask,n⟩::fr,js,(pp.symm.cons _).trans List.perm_middle.symm,
        (pm.cons _).trans List.perm_middle.symm,h.hs⟩
  | @grow xs ys hs rs f n hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.op hp
    rcases split_pick so fs picked with ⟨ar,pa,rfl⟩|⟨fr,pf,rfl⟩
    · exact Or.inl ⟨_,.grow pa hv,fs,js,h.ow,pm.cons _,h.hs⟩
    · obtain ⟨bs,pb,pp⟩ := transport_pick h.ow.symm (append_pick sw pf)
      exact Or.inr ⟨_,.grow pb hv,⟨f.mask,n⟩::fr,js,(pm.cons _).trans List.perm_middle.symm,
        (pp.symm.cons _).trans List.perm_middle.symm,h.hs⟩
  | @bare xs ys hs rs p v hp hv =>
    obtain ⟨qs,picked,pm⟩ := transport_pick h.hs hp
    have hdouble : (sh++js++js).Perm (sh++(js++js)) := by simp [List.append_assoc]
    obtain ⟨qs',picked',pm'⟩ := transport_pick hdouble picked
    rcases split_pick sh (js++js) picked' with ⟨ar,pa,rfl⟩|⟨br,pb,rfl⟩
    · exact Or.inl ⟨_,.bare pa hv,fs,js,h.ow,h.op,by
        have h' := (pm.trans pm').cons v
        simpa [List.append_assoc] using h'⟩
    · have doubled {fr : List Nat} (pf : Pick p js fr) (left : br.Perm (js++fr)) :
          ∃ t, Move R ⟨ys,xs,v::rs⟩ t ∧ Pairs ⟨so,sw,sh⟩ t := by
        have hres := (((pm.trans pm').trans (left.append_left sh)).cons v)
        obtain ⟨hr,ph,pr⟩ := transport_pick hres.symm
          (Pick.tail v (append_pick sh (pick_append pf fr)))
        exact ⟨_,.bare ph hv,fs,v::fr,h.op,h.ow,by
          have hh := (pr.symm.cons v)
          apply hh.trans
          apply List.perm_iff_count.2; intro n
          simp only [List.count_cons,List.count_append]; omega⟩
      right
      rcases split_pick js js pb with ⟨fr,pf,rfl⟩|⟨fr,pf,rfl⟩
      · exact doubled pf List.perm_append_comm
      · exact doubled pf (.refl _)

/-- Copycat cancellation, including replies to arbitrary moves on the bare stems. -/
theorem cancel_pairs (h : Pairs s t) : Win R t ↔ Win R s := by
  revert s
  apply (invImage (rank R) Prod.instWellFoundedRelation).wf.induction t
  intro t ih s hp
  obtain ⟨fs,js,h⟩ := hp
  constructor
  · intro win
    obtain ⟨u,mu,lose⟩ := (win_iff _ _).1 win
    rcases project_move h mu with ⟨v,mv,hp⟩|⟨v,mv,hp⟩
    · exact (win_iff _ _).2 ⟨v,mv,fun hw => lose ((ih u (decreases mu) hp).2 hw)⟩
    · apply (ih v (lex3 (decreases mv) (decreases mu)) hp).1
      exact Classical.byContradiction (fun no => lose ((win_iff _ _).2 ⟨v,mv,no⟩))
  · intro win
    obtain ⟨v,mv,lose⟩ := (win_iff _ _).1 win
    obtain ⟨u,mu,hp⟩ := lift_move h mv
    exact (win_iff _ _).2 ⟨u,mu,fun w => lose ((ih u (decreases mu) ⟨_,_,hp⟩).1 w)⟩

end DyadicGarden

/-! ## Flowers -/

namespace DyadicGarden
open SuitedGame GardenFormula XorBounds
open NormalGarden (nim nim_pick nim_target xzero xlc xrc)

theorem bare_iff (R : Rules) (hs : List Nat) : Win R ⟨[],[],hs⟩ ↔ nim hs≠0 := by
  have h := one_color R ⟨[],[],hs⟩
  constructor
  · intro w e; exact h.2 rfl (by simp [e,stems,nim]) w
  · intro n; apply h.1 rfl (Or.inl ?_); simpa [stems,nim] using n

theorem behind_only (R : Rules) (ps bs : List Flower) (hs : List Nat) (len : bs.length<ps.length) :
    Win R ⟨ps,bs,hs⟩ ↔ ∃ f rs v, Pick f ps rs ∧ v≤f.mask ∧ ¬Win R ⟨bs,rs,v::hs⟩ := by
  rw [win_iff]
  constructor
  · rintro ⟨t,m,lose⟩
    cases m with
    | bare => exact False.elim (lose (more_wins _ _ len))
    | own p _ | fade p _ | shrink p _ | grow p _ =>
      have l := p.length; exact False.elim (lose (more_wins _ _ (by dsimp; omega)))
    | opp hp hv => exact ⟨_,_,_,hp,hv,lose⟩
  · rintro ⟨_,_,_,hp,hv,lose⟩; exact ⟨_,.opp hp hv,lose⟩

theorem single_pick {a b : α} (p : Pick a [b] rs) : a=b ∧ rs=[] := by
  cases p with
  | head => exact ⟨rfl,rfl⟩
  | tail _ h => cases h

private def ComparePair (R : Rules) (s : Pos) := ∀ a b hs, s=⟨[a],[b],hs⟩ → a.mask=b.mask →
  ((a.mag<b.mag ∨ (a.mag≤b.mag ∧ nim hs≠0)) → Win R s) ∧
  (b.mag≤a.mag → nim hs=0 → ¬Win R s)

private theorem compare_pair (R : Rules) (s : Pos) : ComparePair R s := by
  apply (invImage (rank R) Prod.instWellFoundedRelation).wf.induction s
  intro s ih a b hs eq masks
  subst s
  constructor
  · intro prior
    by_cases z : nim hs=0
    · have lt : a.mag<b.mag := by omega
      rcases R.between lt with ⟨c,hd,hc⟩|⟨c,hu,hc⟩
      · have m : Move R ⟨[a],[b],hs⟩ ⟨[⟨b.mask,c⟩],[a],hs⟩ := .shrink (.head _) hd
        exact (win_iff _ _).2 ⟨_,m,(ih _ (decreases m) _ _ _ rfl masks.symm).2 hc z⟩
      · have m : Move R ⟨[a],[b],hs⟩ ⟨[b],[⟨a.mask,c⟩],hs⟩ := .grow (.head _) hu
        exact (win_iff _ _).2 ⟨_,m,(ih _ (decreases m) _ _ _ rfl masks.symm).2 hc z⟩
    · obtain ⟨p,rs,v,hp,hv,he⟩ := nim_target hs 0 (by omega)
      have m : Move R ⟨[a],[b],hs⟩ ⟨[b],[a],v::rs⟩ := .bare hp hv
      exact (win_iff _ _).2 ⟨_,m,(ih _ (decreases m) _ _ _ rfl masks.symm).2 (by omega) he⟩
  · intro small zero w
    obtain ⟨t,m,lose⟩ := (win_iff _ _).1 w
    have rec := ih t (decreases m)
    apply lose
    cases m with
    | @bare _ _ _ rs h v hp hv =>
      apply (rec _ _ _ rfl masks.symm).1 (Or.inr ⟨small,?_⟩)
      have hh := nim_pick hp
      rw [zero] at hh
      have e := (xzero _ _).1 hh.symm
      change v ^^^ nim rs≠0
      rw [ne_eq,xzero,←e]; omega
    | opp p hv =>
      obtain ⟨rfl,rfl⟩ := single_pick p
      apply (win_iff _ _).2 ⟨_,.opp (.head _) (Nat.le_trans hv (Nat.le_of_eq masks)),?_⟩
      rw [bare_iff]; simp [nim,←Nat.xor_assoc,zero]
    | own p _ | fade p _ =>
      obtain ⟨rfl,rfl⟩ := single_pick p
      exact more_wins _ _ (by simp)
    | shrink p h =>
      obtain ⟨rfl,rfl⟩ := single_pick p
      apply (rec _ _ _ rfl masks.symm).1 (Or.inl ?_)
      have lt := (R.shrink h).1; dsimp; omega
    | grow p h =>
      obtain ⟨rfl,rfl⟩ := single_pick p
      apply (rec _ _ _ rfl masks.symm).1 (Or.inl ?_)
      have lt := (R.grow h).1; dsimp; omega

def Weaker (a b : Flower) := b.mask<a.mask ∨ (a.mask=b.mask ∧ a.mag<b.mag)

theorem pair_win (R : Rules) (a b : Flower) (weak : Weaker a b) (hs : List Nat) :
    Win R ⟨[a],[b],hs⟩ := by
  rcases weak with tall|⟨eq,less⟩
  · have u := upper_mono a.mask 0 (nim hs) (Nat.zero_le _)
    rw [upper_zero] at u
    obtain ⟨v,hv,he⟩ := upper_attained a.mask (nim hs)
    apply (win_iff _ _).2 ⟨_,.opp (.head _) hv,?_⟩
    rw [behind_only _ _ _ _ (by simp)]
    rintro ⟨f,rs,w,hf,hw,lose⟩
    obtain ⟨rfl,rfl⟩ := single_pick hf
    apply lose ((bare_iff _ _).2 ?_)
    simp only [nim,ne_eq,xzero]
    rw [Nat.xor_comm v,←he]; omega
  · exact (compare_pair R _ a b hs rfl eq).1 (Or.inl less)

theorem reorder (pa : a.Perm b) (pc : c.Perm e) (ph : x.Perm y) :
    Win R ⟨a,c,x⟩ ↔ Win R ⟨b,e,y⟩ :=
  cancel_pairs ⟨[],[],by simpa using pa,by simpa using pc,by simpa using ph⟩

theorem facing_weakest (R : Rules) (a : Flower) (ha : a∈as') (weak : ∀ b∈bs, Weaker a b)
    (len : as'.length=bs.length) (hs : List Nat) : Win R ⟨as',bs,hs⟩ := by
  have aux (rs : List Flower) (bs : List Flower) (size : rs.length+1=bs.length)
      (all' : ∀ b∈bs, Weaker a b) (hs : List Nat) : Win R ⟨a::rs,bs,hs⟩ := by
    induction rs generalizing bs hs with
    | nil =>
      cases bs with
      | nil => simp at size
      | cons b tail =>
        have emp : tail=[] := List.length_eq_zero_iff.1 (by simpa using size.symm)
        subst tail; exact pair_win R a b (all' b (.head _)) hs
    | cons p rs ih =>
      apply (win_iff _ _).2 ⟨_,.opp (.tail a (.head rs)) (Nat.zero_le _),?_⟩
      rw [behind_only _ _ _ _ (by simp at size; dsimp; omega)]
      rintro ⟨b,br,w,hb,_,no⟩
      have le := hb.length
      exact no (ih br (by simp at size; omega) (fun c hc => all' c ((pick_perm hb).mem_iff.2 (.tail _ hc))) _)
  have pp := List.perm_cons_erase ha
  have l := pp.length_eq
  exact (reorder pp (.refl _) (.refl _)).2 (aux (as'.erase a) bs (by simp at l; omega) weak hs)

end DyadicGarden

/-! ## DyadicSolver -/

namespace DyadicGarden
open SuitedGame GardenFormula
open NormalGarden (nim anyUpTo any_spec)

def Separate (a b : List Flower) := ∀ f∈a, ∀ g∈b,f≠g

theorem own_weak_only (R : Rules) {a : Flower} (aown : a∈bs) (weak : ∀ b∈ps,Weaker a b)
    (len : ps.length=bs.length) (hs : List Nat) :
    Win R ⟨ps,bs,hs⟩ ↔ ∃ f rs v, Pick f ps rs ∧ v≤f.mask ∧ ¬Win R ⟨bs,rs,v::hs⟩ := by
  constructor
  · intro w
    obtain ⟨t,m,lose⟩ := (win_iff _ _).1 w
    cases m with
    | opp hp hv => exact ⟨_,_,_,hp,hv,lose⟩
    | own p _ | fade p _ =>
      have l := p.length
      exact False.elim (lose (more_wins _ _ (by dsimp; omega)))
    | bare => exact False.elim (lose (facing_weakest R a aown weak len.symm _))
    | @shrink _ _ _ br f n p cut =>
      have l := p.length
      have lt := (R.shrink cut).1
      by_cases same : f=a
      · apply False.elim (lose (facing_weakest R ⟨f.mask,n⟩ (.head _) _ (by dsimp; omega) _))
        intro g hg
        have old := weak g hg
        subst a; unfold Weaker at *; dsimp; omega
      · have mem := (pick_perm p).mem_iff.1 aown
        have htail : a∈br := (List.mem_cons.1 mem).resolve_left (Ne.symm same)
        exact False.elim (lose (facing_weakest R a (.tail _ htail) weak (by dsimp; omega) _))
    | @grow _ _ _ pr f n p cut =>
      have l := p.length
      have lt := (R.grow cut).1
      apply False.elim (lose (facing_weakest R a aown _ (by dsimp; omega) _))
      intro g hg
      rcases List.mem_cons.1 hg with rfl|ht
      · have old := weak f ((pick_perm p).mem_iff.2 (.head _))
        unfold Weaker at *; dsimp; omega
      · exact weak g ((pick_perm p).mem_iff.2 (.tail _ ht))
  · rintro ⟨_,_,_,hp,hv,lose⟩; exact (win_iff _ _).2 ⟨_,.opp hp hv,lose⟩

instance (a b : Flower) : Decidable (Weaker a b) := by unfold Weaker; infer_instance

private theorem weak_trichotomy (a b : Flower) : a=b ∨ Weaker a b ∨ Weaker b a := by
  cases a; cases b; simp [Weaker,Flower.mk.injEq]; omega

private theorem trans_weak (h : Weaker a b) (k : Weaker b c) : Weaker a c := by
  unfold Weaker at *; omega

private theorem min_flower (a : Flower) (ls : List Flower) :
    ∃ w∈a::ls, ∀ f∈a::ls, w=f ∨ Weaker w f := by
  induction ls generalizing a with
  | nil => simp [Weaker]
  | cons b bs ih =>
    obtain ⟨w,hw,least⟩ := ih b
    by_cases wa : Weaker w a
    · exact ⟨w,.tail _ hw,fun f hf => (List.mem_cons.1 hf).elim (fun h => h ▸ Or.inr wa) (least f)⟩
    · exact ⟨a,.head _,fun f hf => by
        rcases List.mem_cons.1 hf with rfl|ht
        · exact Or.inl rfl
        · rcases weak_trichotomy a w with rfl|less|no
          · exact least f ht
          · rcases least f ht with rfl|h
            · exact Or.inr less
            · exact Or.inr (trans_weak less h)
          · exact False.elim (wa no)⟩

def facing (ps bs : List Flower) :=
  ps.any (fun a => bs.all (fun b => decide (Weaker a b)))

theorem facing_spec (ps bs : List Flower) : facing ps bs=true ↔ ∃ a∈ps,∀ b∈bs, Weaker a b := by
  simp [facing]

theorem facing_reverse {a : Flower} (dis : Separate (a::ps) bs) (no : facing (a::ps) bs=false) :
    facing bs (a::ps)=true := by
  obtain ⟨w,hw,minimal⟩ := min_flower a (ps++bs)
  change w∈(a::ps)++bs at hw
  rcases List.mem_append.1 hw with left|right
  · have hw' : facing (a::ps) bs=true := (facing_spec _ _).2 ⟨w,left,fun b hb =>
      (minimal b (List.mem_append_right (a::ps) hb)).resolve_left (dis w left b hb)⟩
    simp_all
  · exact (facing_spec _ _).2 ⟨w,right,fun b hb =>
      (minimal b (List.mem_append_left bs hb)).resolve_left (Ne.symm (dis b hb w right))⟩

def cancel : List Flower → List Flower → List Flower × List Flower
  | [],ys => ([],ys)
  | f::fs,ys => if f∈ys then cancel fs (ys.erase f) else
      let r := cancel fs ys
      (f::r.1,r.2)

theorem cancel_spec (ps bs : List Flower) :
    let r := cancel ps bs
    Separate r.1 r.2 ∧ ∃ fs, ps.Perm (r.1++fs) ∧ bs.Perm (r.2++fs) := by
  induction ps generalizing bs with
  | nil => refine ⟨?_,[],.nil,by simp [cancel]⟩; intro _ h; cases h
  | cons p ps ih =>
    dsimp only [cancel]
    split
    next hp =>
      obtain ⟨dis,fs,pa,pb⟩ := ih (bs.erase p)
      exact ⟨dis,p::fs,(pa.cons p).trans List.perm_middle.symm,
        (List.perm_cons_erase hp).trans ((pb.cons p).trans List.perm_middle.symm)⟩
    next hp =>
      obtain ⟨dis,fs,pa,pb⟩ := ih bs
      refine ⟨?_,fs,pa.cons p,pb⟩
      intro m hm k hk he
      rcases List.mem_cons.1 hm with rfl|ha
      · subst k; exact hp (pb.mem_iff.2 (List.mem_append_left _ hk))
      · exact dis m ha k hk he

/-- A terminal test for the binary search. None means a cut of an opposing stem is required. -/
def terminal (ps bs : List Flower) (x : Nat) : Option Bool :=
  if ps.length<bs.length then some true else if bs.length+1<ps.length then some false
  else if ps=[] then some (decide (0<x)) else
    if ps.length=bs.length ∧ facing ps bs=true then some true else none

theorem terminal_rule (R : Rules) (dis : Separate ps bs) (hs : List Nat) :
    Win R ⟨ps,bs,hs⟩ ↔ match terminal ps bs (nim hs) with
      | some b => b=true
      | none => ∃ f rs v, Pick f ps rs ∧ v≤f.mask ∧ ¬Win R ⟨bs,rs,v::hs⟩ := by
  unfold terminal
  by_cases more : ps.length<bs.length
  · simp [more,more_wins R ⟨ps,bs,hs⟩ more]
  · rw [if_neg more]
    by_cases less : bs.length+1<ps.length
    · rw [if_pos less,behind_only _ _ _ _ (by omega)]
      constructor
      · rintro ⟨_,_,_,hp,_,no⟩; have l := hp.length; exact False.elim (no (more_wins _ _ (by dsimp; omega)))
      · intro h; contradiction
    · rw [if_neg less]
      cases ps with
      | nil =>
        have emp : bs=[] := List.length_eq_zero_iff.1 (by change ¬0<bs.length at more; omega)
        subst bs; simp [bare_iff]; omega
      | cons a ps =>
        rw [if_neg (by simp)]
        by_cases eq : (a::ps).length=bs.length
        · by_cases ahead : facing (a::ps) bs=true
          · obtain ⟨f,hf,minimal⟩ := (facing_spec _ _).1 ahead
            simp [eq,ahead,facing_weakest R f hf minimal eq hs]
          · have hrev := facing_reverse dis (by cases h : facing (a::ps) bs <;> simp_all)
            obtain ⟨f,hf,minimal⟩ := (facing_spec _ _).1 hrev
            rw [if_neg (by simp [ahead])]
            exact own_weak_only R hf minimal eq hs
        · rw [if_neg (fun h => eq h.1)]
          exact behind_only _ _ _ _ (by omega)

def search : Nat → List Flower → List Flower → Nat → Bool
  | 0,_,_,x => decide (0<x)
  | k+1,ps,bs,x => match terminal ps bs x with
    | some b => b
    | none => ps.any fun p => anyUpTo (fun v => !search k bs (ps.erase p) (v ^^^ x)) p.mask

theorem search_correct (R : Rules) (ps bs : List Flower) (hs : List Nat) (dis : Separate ps bs) :
    search (ps.length+bs.length) ps bs (nim hs)=true ↔ Win R ⟨ps,bs,hs⟩ := by
  generalize hn : ps.length+bs.length=n
  induction n generalizing ps bs hs with
  | zero =>
    have hp : ps=[] := List.length_eq_zero_iff.1 (by omega)
    have hb : bs=[] := List.length_eq_zero_iff.1 (by omega)
    subst ps; subst bs; simp [search,bare_iff]; omega
  | succ n ih =>
    rw [terminal_rule R dis hs,search]
    cases ht : terminal ps bs (nim hs) with
    | some b => rfl
    | none =>
      simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
      have child (p : Flower) (hp : p∈ps) (v : Nat) :
          search n bs (ps.erase p) (v ^^^ nim hs)=true ↔ Win R ⟨bs,ps.erase p,v::hs⟩ := by
        have h := pick_erase hp
        have l := h.length
        apply ih _ _ (v::hs) _ (by omega)
        intro b hb a ha e; exact dis a ((pick_perm h).mem_iff.2 (.tail _ ha)) b hb e.symm
      constructor
      · rintro ⟨p,hp,v,hv,no⟩
        exact ⟨p,_,v,pick_erase hp,hv,fun w => no ((child p hp v).2 w)⟩
      · rintro ⟨p,rs,v,hp,hv,no⟩
        have pm := (pick_perm hp).mem_iff.2 (.head _)
        refine ⟨p,pm,v,hv,fun w => no ?_⟩
        have perm := ((List.perm_cons_erase pm).symm.trans (pick_perm hp)).cons_inv
        exact (reorder (.refl _) perm (.refl _)).1 ((child p pm v).1 w)

def solve (s : Pos) :=
  let r := cancel s.op s.ow
  search (r.1.length+r.2.length) r.1 r.2 (nim s.hs)

/-- The search never enumerates a move on a blossom. Its result depends on magnitudes only
    through equality and order, even when the normal-play game has very long blossom lines. -/
theorem solve_correct (R : Rules) (s : Pos) : solve s=true ↔ Win R s := by
  obtain ⟨hi,fs,pa,pb⟩ := cancel_spec s.op s.ow
  exact (search_correct R _ _ _ hi).trans
    (cancel_pairs (s:=⟨(cancel s.op s.ow).1,(cancel s.op s.ow).2,s.hs⟩) (t:=s)
      ⟨fs,[],pa,pb,by simp⟩).symm

end DyadicGarden

/-! ## Dyadics -/

namespace DyadicGarden

/-- On grid d the positive integer m denotes the value m/2^d. A right option
    exists precisely for a noninteger. At an odd numerator, the adjacent even
    numerators are the two canonical Conway options. An even numerator is
    evaluated on the coarser grid. At grid zero the game is an integer. -/
def leftNum : Nat → Nat → Nat
  | 0,m => m-1
  | d+1,m => if m%2=0 then 2*leftNum d (m/2) else m-1

def rightNum : Nat → Nat → Option Nat
  | 0,_ => none
  | d+1,m => if m%2=0 then (rightNum d (m/2)).map (2*·) else some (m+1)

def birth : Nat → Nat → Nat
  | 0,m => m
  | d+1,m => if m%2=0 then birth d (m/2) else 1+max (birth d (m/2)) (birth d ((m+1)/2))

theorem left_bounds (d m : Nat) (pos : 0<m) :
    leftNum d m<m ∧ birth d (leftNum d m)<birth d m := by
  induction d generalizing m with
  | zero => simp [leftNum,birth]; omega
  | succ d ih =>
    by_cases even : m%2=0
    · obtain ⟨lo,rank⟩ := ih (m/2) (by omega)
      simp only [leftNum,birth,even,if_true, Nat.mul_mod_right,Nat.zero_mod, Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact ⟨by omega,rank⟩
    · have e : (m-1)%2=0 := by omega
      have div : (m-1)/2=m/2 := by omega
      simp only [leftNum,birth,even,if_false,e,if_true,div]
      omega

theorem right_bounds (h : rightNum d m=some r) : m<r ∧ birth d r<birth d m := by
  induction d generalizing m r with
  | zero => simp [rightNum] at h
  | succ d ih =>
    by_cases even : m%2=0
    · simp only [rightNum,even,if_true] at h
      cases opt : rightNum d (m/2) with
      | none => simp [opt] at h
      | some q =>
        simp [opt] at h; subst r
        obtain ⟨lt,rank⟩ := ih opt
        simp only [birth,even,if_true,Nat.mul_mod_right,Nat.zero_mod,Nat.mul_div_cancel_left _ (by decide : 0<2)]
        exact ⟨by omega,rank⟩
    · simp [rightNum,even] at h; subst r
      have e : (m+1)%2=0 := by omega
      simp only [birth,even,e,if_false,if_true]
      omega

theorem grid_between (d a b : Nat) (lt : b<a) :
    b ≤ leftNum d a ∨ ∃ t, rightNum d b=some t ∧ t≤a := by
  induction d generalizing a b with
  | zero => left; simp [leftNum]; omega
  | succ d ih =>
    by_cases ea : a%2=0
    · by_cases eb : b%2=0
      · rcases ih (a/2) (b/2) (by omega) with h|⟨t,op,h⟩
        · left; simp [leftNum,ea]; omega
        · right; exact ⟨2*t,by simp [rightNum,eb,op],by omega⟩
      · right; exact ⟨b+1,by simp [rightNum,eb],by omega⟩
    · left; simp [leftNum,ea]; omega

def gridRules (d : Nat) : Rules where
  down a b := leftNum d (a+1) = b.elim 0 Nat.succ
  up a b := rightNum d (a+1)=some (b+1)
  birthday a := birth d (a+1)
  shrink := by
    intro a b h
    change leftNum d (a+1)=b+1 at h
    have l := left_bounds d (a+1) (by omega)
    rw [h] at l; exact ⟨by omega,l.2⟩
  grow := by
    intro a b h
    have hh := right_bounds h
    exact ⟨by omega,hh.2⟩
  left_option := by
    intro a
    cases e : leftNum d (a+1) with
    | zero => exact ⟨none,rfl⟩
    | succ b => exact ⟨some b,rfl⟩
  between := by
    intro a b h
    rcases grid_between d (a+1) (b+1) (by omega) with l|⟨r,hr,le⟩
    · cases e : leftNum d (a+1) with
      | zero => omega
      | succ c => exact Or.inl ⟨c,rfl,by omega⟩
    · have inc := (right_bounds hr).1
      cases r with
      | zero => omega
      | succ c => exact Or.inr ⟨c,hr,by omega⟩

theorem dyadic_solver (d : Nat) (s : Pos) : solve s=true ↔ Win (gridRules d) s :=
  solve_correct _ _

structure EncodedFlower where
  mask : Nat
  numerator : Nat
  positive : 0<numerator
  exponent : Nat

def liftFlower (d : Nat) (f : EncodedFlower) : Flower :=
  ⟨f.mask,f.numerator*2^(d-f.exponent)-1⟩

theorem lift_value (d) (f : EncodedFlower) :
    (liftFlower d f).mag+1=f.numerator*2^(d-f.exponent) := by
  have h := Nat.mul_pos f.positive (Nat.two_pow_pos (d-f.exponent))
  dsimp [liftFlower]; omega

theorem scaled_size (d) (f : EncodedFlower) :
    (liftFlower d f).mag<2^(f.numerator.log2+1+d) := by
  have a := Nat.lt_log2_self (n:=f.numerator)
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show d-f.exponent≤d by omega)
  have p := Nat.mul_le_mul_left f.numerator b
  have q := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos d)
  rw [Nat.pow_add]; dsimp [liftFlower]; omega

end DyadicGarden

/-! ## DyadicInput -/

namespace DyadicGarden
open SuitedGame GardenFormula

def unitFlowers (ns : List Nat) := ns.map (fun p => Flower.mk p 0)

def liftUnits (s : NormalGarden.Position) : Pos := ⟨unitFlowers s.opposite,unitFlowers s.own,s.heaps⟩

private theorem lift_unit_move (m : NormalGarden.Move s t) : Move (gridRules 0) (liftUnits s) (liftUnits t) := by
  cases m with
  | bare p h => exact .bare p h
  | opponent p h => exact .opp (pick_map (fun p => Flower.mk p 0) p) h
  | @owned _ _ _ rs p v pp hv =>
    by_cases he : v≤p
    · exact .own (pick_map (fun p => Flower.mk p 0) pp) he
    · have e : v=p+1 := by omega
      subst v; exact .fade (pick_map (fun p => Flower.mk p 0) pp) rfl

private theorem project_unit_move (s : NormalGarden.Position) (m : Move (gridRules 0) (liftUnits s) t) :
    ∃ u, NormalGarden.Move s u ∧ t=liftUnits u := by
  rcases s with ⟨op,ow,hs⟩
  cases m with
  | bare hp hv => exact ⟨_,.bare hp hv,rfl⟩
  | opp p hv =>
    obtain ⟨a,rs,hp,rfl,rfl⟩ := pick_map_inv (fun p => Flower.mk p 0) p
    exact ⟨_,.opponent hp hv,rfl⟩
  | own p hv =>
    obtain ⟨a,rs,hp,rfl,rfl⟩ := pick_map_inv (fun p => Flower.mk p 0) p
    exact ⟨_,.owned hp (Nat.le_trans hv (Nat.le_succ _)),rfl⟩
  | fade p _ =>
    obtain ⟨a,rs,hp,rfl,rfl⟩ := pick_map_inv (fun p => Flower.mk p 0) p
    exact ⟨_,.owned hp (Nat.le_refl _),rfl⟩
  | shrink p h | grow p h =>
    obtain ⟨a,rs,hp,rfl,rfl⟩ := pick_map_inv (fun p => Flower.mk p 0) p
    simp [gridRules,leftNum,rightNum] at h

theorem unit_embedding (s : NormalGarden.Position) : NormalGarden.Win s ↔ Win (gridRules 0) (liftUnits s) := by
  apply (invImage NormalGarden.rank Prod.instWellFoundedRelation).wf.induction s
  intro s ih
  rw [NormalGarden.win_iff,win_iff]
  constructor
  · rintro ⟨t,m,no⟩
    exact ⟨_,lift_unit_move m,fun w => no ((ih _ (NormalGarden.move_lt m)).2 w)⟩
  · rintro ⟨t,m,no⟩
    obtain ⟨u,move,rfl⟩ := project_unit_move s m
    exact ⟨_,move,fun w => no ((ih _ (NormalGarden.move_lt move)).1 w)⟩

theorem qbf_iff_dyadic (f : Hackengarden.QCNF) : TrueQBF f.toInstance ↔
    Win (gridRules 0) (liftUnits (Hackengarden.encode f)) :=
  (Hackengarden.encode_correct f).trans (unit_embedding _)

structure Input where
  op : List EncodedFlower
  ow : List EncodedFlower
  heaps : List Nat

def grid (s : Input) := ((s.op++s.ow).map EncodedFlower.exponent).foldr max 0

def position (s : Input) : Pos := ⟨s.op.map (liftFlower (grid s)),s.ow.map (liftFlower (grid s)),s.heaps⟩

theorem grid_covers (s : Input) (f : EncodedFlower) (hf : f∈s.op++s.ow) : f.exponent≤grid s := by
  unfold grid
  have max' (ls : List EncodedFlower) (hm : f∈ls) : f.exponent≤(ls.map EncodedFlower.exponent).foldr max 0 := by
    induction ls with
    | nil => cases hm
    | cons a ls ih =>
      rcases List.mem_cons.1 hm with rfl|ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)
  exact max' _ hf

theorem alignment (s : Input) (f : EncodedFlower) (hf : f∈s.op++s.ow) :
    ((liftFlower (grid s) f).mag+1)*2^f.exponent = f.numerator*2^(grid s) := by
  have h := grid_covers s f hf
  rw [lift_value,Nat.mul_assoc,←Nat.pow_add,show grid s-f.exponent+f.exponent=grid s by omega]

def decideInput (s : Input) := solve (position s)

theorem input_correct (s : Input) : decideInput s=true ↔ Win (gridRules (grid s)) (position s) :=
  dyadic_solver _ _

end DyadicGarden

/-! ## GeneralMachine -/

namespace GardenSearch
open SuitedGame GardenFormula NormalGarden BareWrapper

/-- A game with a polynomially bounded number of alternating card cuts and a
    terminal test; a card's numerical mask is decoded from its stored word. -/
structure Policy where
  mask : Nat → Nat
  mask_le : ∀ p, mask p≤p
  stop : Node → Option Bool
  empty : ∀ s, s.hand=[] → ∃ b, stop s=some b

namespace Policy

def child (P : Policy) (d : Nat) (s : Node) (j : Nat) : Option Node :=
  let (p,v) := choice d j
  if p∈s.hand ∧ v≤P.mask p then some ⟨s.other,s.hand.erase p,v ^^^ s.score⟩ else none

theorem child_facts (P : Policy) (h : P.child d s j=some t) (hs : Bounded d s) :
    t.size+1=s.size ∧ Bounded d t := by
  simp only [child,choice] at h
  by_cases hp : j/2^d∈s.hand ∧ j%2^d≤P.mask (j/2^d)
  · simp only [if_pos hp,Option.some.injEq] at h
    subst t
    have l := (pick_erase hp.1).length
    exact ⟨by dsimp [Node.size]; omega,hs.2.1,(small_pick hs.1 (pick_erase hp.1)).2,
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) hs.2.2⟩
  · simp [hp] at h

def answer (P : Policy) : Nat → Node → Bool
  | 0,s => (P.stop s).getD false
  | k+1,s => match P.stop s with
    | some b => b
    | none => s.hand.any (fun p => anyUpTo (fun v => !P.answer k ⟨s.other,s.hand.erase p,v ^^^ s.score⟩) (P.mask p))

def estimate (P : Policy) (d : Nat) (s : Node) (j : Nat) : Bool :=
  match P.stop s with
  | some b => b
  | none => (List.range j).any (fun i => match P.child d s i with
    | none => false | some t => !P.answer t.size t)

theorem full_answer (P : Policy) (hs : Bounded d s) : P.estimate d s (full d)=P.answer s.size s := by
  generalize eq : s.size=n
  cases n with
  | zero =>
    have emp : s.hand=[] := List.length_eq_zero_iff.1 (by dsimp [Node.size] at eq; omega)
    obtain ⟨b,h⟩ := P.empty s emp
    simp [estimate,answer,h]
  | succ k =>
    cases e : P.stop s with
    | some b => simp [estimate,answer,e]
    | none =>
      simp only [estimate,answer,e]
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true,List.mem_range,any_spec]
      constructor
      · rintro ⟨j,_,ok⟩
        by_cases hp : j/2^d∈s.hand ∧ j%2^d≤P.mask (j/2^d)
        · let t : Node := ⟨s.other,s.hand.erase (j/2^d),j%2^d ^^^ s.score⟩
          have hh : P.child d s j=some t := by simp [child,choice,hp,t]
          have len := (P.child_facts hh hs).1
          have et : t.size=k := by omega
          exact ⟨_,hp.1,_,hp.2,by simpa only [hh,et] using ok⟩
        · simp [child,choice,hp] at ok
      · rintro ⟨p,hp,v,hv,ok⟩
        have vv : v<2^d := Nat.lt_of_le_of_lt (Nat.le_trans hv (P.mask_le p)) (hs.1 p hp)
        let j := 2^d*p+v
        have ej : choice d j=(p,v) := by
          simp [j,choice,Nat.mul_add_div (Nat.two_pow_pos d),Nat.mul_add_mod,Nat.div_eq_of_lt vv,Nat.mod_eq_of_lt vv]
        have len : j<full d := by
          rw [full,show 2*d=d+d by omega,Nat.pow_add]
          have h := Nat.mul_le_mul_left (2^d) (show p+1≤2^d from hs.1 p hp)
          rw [Nat.mul_succ] at h; dsimp [j]; omega
        let t : Node := ⟨s.other,s.hand.erase p,v ^^^ s.score⟩
        have hh : P.child d s j=some t := by simp [child,ej,hp,hv,t]
        have size := (P.child_facts hh hs).1
        have et : t.size=k := by omega
        exact ⟨j,len,by simpa only [hh,et] using ok⟩

def step (P : Policy) (d : Nat) : State → State
  | (.ret b,[]) => (.ret b,[])
  | (.ret b,f::fs) => if b then (.visit f,fs) else (.ret true,fs)
  | (.visit ⟨s,j⟩,fs) =>
    match P.stop s with
    | some b => (.ret b,fs)
    | none => match j with
      | 0 => (.ret false,fs)
      | j+1 => match P.child d s j with
        | none => (.visit ⟨s,j⟩,fs)
        | some t => (.visit ⟨t,full d⟩,⟨s,j⟩::fs)

inductive Path (P : Policy) (d : Nat) : State → State → Prop
  | refl (s) : Path P d s s
  | next {s t} : Path P d (P.step d s) t → Path P d s t

theorem Path.trans {P : Policy} (a : P.Path d s t) (b : P.Path d t u) : P.Path d s u := by
  induction a with
  | refl => exact b
  | next _ ih => exact .next (ih b)

theorem run (P : Policy) (d : Nat) (s : Node) (j : Nat) (hs : Bounded d s) (fs : List Frame) :
    P.Path d (.visit ⟨s,j⟩,fs) (.ret (P.estimate d s j),fs) := by
  cases halt : P.stop s with
  | some b => apply Path.next; simp [step,estimate,halt]; exact .refl _
  | none =>
    cases j with
    | zero => apply Path.next; simp [step,estimate,halt]; exact .refl _
    | succ j =>
      have eq : P.estimate d s (j+1) = (P.estimate d s j || match P.child d s j with
            | none => false | some t => !P.answer t.size t) := by
        simp [estimate,halt,List.range_succ,List.any_append]
      rw [eq]
      cases e : P.child d s j with
      | none => apply Path.next; simpa [step,halt,e] using P.run d s j hs fs
      | some t =>
        have b := P.child_facts e hs
        apply Path.next
        simp only [step,halt,e]
        have h := P.run d t (full d) b.2 (⟨s,j⟩::fs)
        rw [P.full_answer b.2] at h
        apply h.trans
        cases he : P.answer t.size t
        · apply Path.next; simp [step,he]; exact .refl _
        · apply Path.next; simpa [step,he] using P.run d s j hs fs
termination_by (s.size,j)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem step_ok (P : Policy) (h : StackOK d n (pending c)) : StackOK d n (pending (P.step d c)) := by
  rcases c with ⟨ctl,fs⟩
  cases ctl with
  | ret b =>
    cases fs with
    | nil => exact h
    | cons f fs => cases b; cases h with | push _ _ _ tail => exact tail
                   exact h
  | visit f =>
    rcases f with ⟨s,j⟩
    cases h with
    | push bound slots size tail =>
      cases halt : P.stop s with
      | some b => simpa [step,halt,pending] using tail
      | none =>
        cases j with
        | zero => simpa [step,halt,pending] using tail
        | succ j =>
          cases hc : P.child d s j with
          | none => simpa [step,pending,halt,hc] using StackOK.push bound (show j≤full d by omega) size tail
          | some t =>
            have dt := P.child_facts hc bound
            have rest := StackOK.push bound (show j≤full d by omega) size tail
            have sz : t.size + (⟨s,j⟩::fs : List Frame).length ≤ n := by simp only [List.length_cons]; omega
            simpa [step,pending,halt,hc] using StackOK.push dt.2 (Nat.le_refl _) sz rest

theorem path_ok {P : Policy} (h : P.Path d a b) (bound : StackOK d n (pending a)) : StackOK d n (pending b) := by
  induction h with
  | refl => exact bound
  | next _ ih => exact ih (P.step_ok bound)

theorem space (P : Policy) (s : Node) (hs : Bounded d s) (hn : s.size≤n) :
    let start : State := (.visit ⟨s,full d⟩,[])
    P.Path d start (.ret (P.answer s.size s),[]) ∧
    ∀ c, P.Path d start c → readState d n (writeState d c)=c ∧ (writeState d c).length≤spaceBound n d := by
  dsimp only
  constructor
  · have h := P.run d s (full d) hs []
    rwa [P.full_answer hs] at h
  · intro c reach
    have b := path_ok reach (StackOK.push hs (Nat.le_refl _) hn StackOK.nil)
    exact ⟨state_roundtrip b,state_size b⟩

end Policy
end GardenSearch

/-! ## DyadicSpace -/

namespace DyadicGarden
open GardenSearch NormalGarden BareWrapper XorBounds

def pack (k : Nat) (f : Flower) := block k f.mask f.mag
def unpack (k p : Nat) : Flower := ⟨p/2^k,p%2^k⟩

theorem unpack_pack (h : f.mag<2^k) : unpack k (pack k f)=f := by
  cases f; simp [pack,unpack,block_div,block_mod,h] at *

private theorem decode_inj {k p q : Nat} (h : unpack k p=unpack k q) : p=q := by
  have e := congrArg (pack k) h
  simpa [pack,unpack,split_block] using e

private theorem decode_erase (k p : Nat) (xs : List Nat) :
    (xs.erase p).map (unpack k)=(xs.map (unpack k)).erase (unpack k p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases same : a=p
    · subst a; simp
    · have ne : unpack k a≠unpack k p := fun h => same (decode_inj h)
      simp [List.erase_cons,same,ne,ih]

def policy (k : Nat) : Policy where
  mask p := p/2^k
  mask_le _ := Nat.div_le_self _ _
  stop s := terminal (s.hand.map (unpack k)) (s.other.map (unpack k)) s.score
  empty s emp := by
    cases o : s.other with
    | nil => simp [emp,o,terminal]
    | cons => simp [emp,o,terminal]

theorem decoded_answer (k : Nat) (s : Node) :
    (policy k).answer s.size s= search s.size (s.hand.map (unpack k)) (s.other.map (unpack k)) s.score := by
  generalize eq : s.size=n
  induction n generalizing s with
  | zero =>
    have h : s.hand=[] := List.length_eq_zero_iff.1 (by dsimp [Node.size] at eq; omega)
    have o : s.other=[] := List.length_eq_zero_iff.1 (by dsimp [Node.size] at eq; omega)
    simp [Policy.answer,search,policy,terminal,h,o]
  | succ n ih =>
    rw [Policy.answer,search]
    change (match terminal _ _ _ with | some b => b | none => _) = _
    cases t : terminal (s.hand.map (unpack k)) (s.other.map (unpack k)) s.score with
    | some => rfl
    | none =>
      simp only [List.any_map,Function.comp_def]
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true,any_spec]
      apply exists_congr; intro p
      apply and_congr_right; intro hp
      apply exists_congr; intro v
      apply and_congr_right; intro _
      let child : Node := ⟨s.other,s.hand.erase p,v ^^^ s.score⟩
      have l := (GardenFormula.pick_erase hp).length
      have e : child.size=n := by dsimp [child,Node.size] at *; omega
      simpa [child,decode_erase] using congrArg (fun b => (!b)=true) (ih child e) |> Iff.of_eq


/-- Self-delimiting binary fields, including the ordinary binary denominator 2^e.
    The signs are supplied by the two lists. -/
def inputBits (s : Input) :=
  3 + ((s.op++s.ow).map fun f => 2*(bitlen f.mask+bitlen f.numerator+(f.exponent+1))+3).sum
    + (s.heaps.map fun h => 2*bitlen h+2).sum

private theorem mem_le_sum {ls : List α} (f : α→Nat) (h : a∈ls) : f a≤(ls.map f).sum := by
  induction ls with
  | nil => cases h
  | cons _ _ ih =>
    rcases List.mem_cons.1 h with rfl|ht
    · simp
    · have b := ih ht; simp only [List.map_cons,List.sum_cons]; omega

private theorem lengths_le_sum (ls : List α) (f : α→Nat) (h : ∀ a,0<f a) : ls.length≤(ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih => have p := h a; simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

private theorem flower_bits (s : Input) (h : f∈s.op++s.ow) :
    f.exponent≤inputBits s ∧ bitlen f.numerator≤inputBits s ∧ bitlen f.mask≤inputBits s := by
  have b := mem_le_sum (fun f : EncodedFlower => 2*(bitlen f.mask+bitlen f.numerator+(f.exponent+1))+3) h
  dsimp only at b; unfold inputBits; omega

private theorem grid_bits (s : Input) : grid s≤inputBits s := by
  have bound (ls : List EncodedFlower) (h : ∀ f∈ls,f.exponent≤inputBits s) :
      (ls.map EncodedFlower.exponent).foldr max 0 ≤ inputBits s := by
    induction ls with
    | nil => simp
    | cons f fs ih => exact Nat.max_le.2 ⟨h f (.head _),ih (fun a ha => h a (.tail _ ha))⟩
  exact bound _ (fun _ hf => (flower_bits s hf).1)

private theorem power_mono {a b : Nat} (h : a≤b) : 2^a≤2^b := Nat.pow_le_pow_right (by decide) h

def magWidth (s : Input) := 2*inputBits s
def cardWidth (s : Input) := magWidth s+inputBits s
def survivors (s : Input) := cancel (position s).op (position s).ow
def packedRoot (s : Input) : Node :=
  ⟨(survivors s).1.map (pack (magWidth s)),(survivors s).2.map (pack (magWidth s)),nim s.heaps⟩

private theorem survivors_mem (s : Input) (h : f∈(survivors s).1 ∨ f∈(survivors s).2) :
    ∃ e∈s.op++s.ow, f=liftFlower (grid s) e := by
  obtain ⟨_,xs,pa,pb⟩ := cancel_spec (position s).op (position s).ow
  rcases h with ha|hb
  · have hh := pa.mem_iff.2 (List.mem_append_left xs ha)
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 hh
    exact ⟨e,List.mem_append_left _ he,rfl⟩
  · have hh := pb.mem_iff.2 (List.mem_append_left xs hb)
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 hh
    exact ⟨e,List.mem_append_right _ he,rfl⟩

private theorem survivor_bounds (s : Input) (h : f∈(survivors s).1 ∨ f∈(survivors s).2) :
    f.mag<2^(magWidth s) ∧ f.mask<2^(inputBits s) := by
  obtain ⟨e,he,rfl⟩ := survivors_mem s h
  have facts := flower_bits s he
  have gridB := grid_bits s
  have lim : e.numerator.log2+1+grid s ≤ magWidth s := by unfold magWidth; unfold bitlen at facts; omega
  exact ⟨Nat.lt_of_lt_of_le (scaled_size _ e) (power_mono lim),
    Nat.lt_of_lt_of_le Nat.lt_log2_self (power_mono facts.2.2)⟩

private theorem pack_bound (s : Input) (h : f∈(survivors s).1 ∨ f∈(survivors s).2) :
    pack (magWidth s) f<2^(cardWidth s) := by
  obtain ⟨m,p⟩ := survivor_bounds s h
  have hh := Nat.mul_le_mul_left (2^(magWidth s)) (show f.mask+1≤2^(inputBits s) from p)
  rw [Nat.mul_succ] at hh
  unfold pack block cardWidth; rw [Nat.pow_add]; omega

theorem root_fits (s : Input) : Bounded (cardWidth s) (packedRoot s) ∧ (packedRoot s).size≤inputBits s := by
  obtain ⟨_,xs,pa,pb⟩ := cancel_spec (position s).op (position s).ow
  have la := pa.length_eq; have lb := pb.length_eq
  simp only [position,List.length_map,List.length_append] at la lb
  have total := lengths_le_sum (s.op++s.ow)
    (fun f : EncodedFlower => 2*(bitlen f.mask+bitlen f.numerator+(f.exponent+1))+3) (fun a => Nat.zero_lt_succ _)
  rw [List.length_append] at total
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro p hp; obtain ⟨f,h,rfl⟩ := List.mem_map.1 hp; exact pack_bound s (Or.inl h)
    · intro p hp; obtain ⟨f,h,rfl⟩ := List.mem_map.1 hp; exact pack_bound s (Or.inr h)
    · have hb (ls : List Nat) (h : ∀ v∈ls,v<2^(cardWidth s)) : nim ls<2^(cardWidth s) := by
        induction ls with
        | nil => exact Nat.two_pow_pos _
        | cons v vs ih => exact Nat.xor_lt_two_pow (h v (.head _)) (ih (fun n hn => h n (.tail _ hn)))
      apply hb; intro v hv
      have b := mem_le_sum (fun x : Nat => 2*bitlen x+2) hv
      apply Nat.lt_of_lt_of_le Nat.lt_log2_self (power_mono _)
      change bitlen v≤magWidth s+inputBits s; dsimp only at b; unfold inputBits; omega
  · simp only [packedRoot,Node.size,List.length_map,survivors,position] at *
    unfold inputBits; omega

private theorem maps_back (s : Input) (ls : List Flower) (h : ∀ f∈ls, f.mag<2^(magWidth s)) :
    (ls.map (pack (magWidth s))).map (unpack (magWidth s))=ls := by
  rw [List.map_map]
  calc
    _ = ls.map id := List.map_congr_left (fun a ha => unpack_pack (h a ha))
    _ = ls := List.map_id ls

theorem packed_answer (s : Input) : (policy (magWidth s)).answer (packedRoot s).size (packedRoot s)=decideInput s := by
  rw [decoded_answer]
  simp only [packedRoot,Node.size,List.length_map]
  rw [maps_back s _ (fun _ hf => (survivor_bounds s (Or.inl hf)).1),
      maps_back s _ (fun _ hf => (survivor_bounds s (Or.inr hf)).1)]
  rfl

/-- Correct halting answer in the full canonical-blossom game, with a cubic bound
    on the decodable bit string for every reachable deterministic search state. -/
theorem dyadic_space (s : Input) :
    let n := inputBits s
    let d := cardWidth s
    let start : State := (.visit ⟨packedRoot s,full d⟩,[])
    let P := policy (magWidth s)
    (P.Path d start (.ret (decideInput s),[]) ∧ (decideInput s=true ↔ Win (gridRules (grid s)) (position s))) ∧
      ∀ c, P.Path d start c → readState d n (writeState d c)=c ∧ (writeState d c).length≤spaceBound n (3*n) := by
  dsimp only
  have cert := (policy (magWidth s)).space (packedRoot s) (root_fits s).1 (root_fits s).2
  rw [packed_answer] at cert
  have eq : cardWidth s=3*inputBits s := by unfold cardWidth magWidth; omega
  exact ⟨⟨cert.1,input_correct s⟩,fun c h => ⟨(cert.2 c h).1,eq ▸ (cert.2 c h).2⟩⟩


theorem root_decoded (s : Input) :
    (packedRoot s).hand.map (unpack (magWidth s))=(survivors s).1 ∧
    (packedRoot s).other.map (unpack (magWidth s))=(survivors s).2 :=
  ⟨maps_back s _ (fun _ h => (survivor_bounds s (Or.inl h)).1),
   maps_back s _ (fun _ h => (survivor_bounds s (Or.inr h)).1)⟩

theorem input_cardinalities (s : Input) : s.op.length+s.ow.length+s.heaps.length≤inputBits s := by
  have p := lengths_le_sum (s.op++s.ow)
    (fun f : EncodedFlower => 2*(bitlen f.mask+bitlen f.numerator+(f.exponent+1))+3) (fun _ => Nat.zero_lt_succ _)
  have h := lengths_le_sum s.heaps (fun v => 2*bitlen v+2) (fun _ => Nat.zero_lt_succ _)
  rw [List.length_append] at p; unfold inputBits; omega

end DyadicGarden

/-! ## Alternation -/

namespace GardenSearch
open NormalGarden DyadicGarden

/-- A prenex game with alternating quantifiers over blocks of w Boolean digits.
    Fin (2^w) numbers the possible assignments to one block. -/
def quantified (ex : Bool) (w : Nat) : Nat → (List (Fin (2^w)) → Prop) → Prop
  | 0,p => p []
  | k+1,p => if ex then ∃ j, quantified false w k (fun t => p (j::t))
             else ∀ j, quantified true w k (fun t => p (j::t))

theorem quantified_congr {a b : List (Fin (2^w)) → Prop} (h : ∀ t, a t ↔ b t) :
    quantified ex w k a ↔ quantified ex w k b := by
  induction k generalizing a b ex with
  | zero => exact h []
  | succ k ih =>
    cases ex <;> simp only [quantified,Bool.false_eq_true,if_false,if_true]
    · exact forall_congr' (fun j => ih (fun t => h (j::t)))
    · exact exists_congr (fun j => ih (fun t => h (j::t)))

theorem quantified_const (q : Prop) : quantified ex w k (fun _ => q) ↔ q := by
  induction k generalizing ex with
  | zero => rfl
  | succ k ih =>
    have j : Fin (2^w) := ⟨0,Nat.two_pow_pos _⟩
    cases ex <;> simp [quantified,ih,show Nonempty (Fin (2^w)) from ⟨j⟩]

theorem quantified_dual (p : List (Fin (2^w))→Prop) :
    quantified (!ex) w k (fun t => ¬p t) ↔ ¬quantified ex w k p := by
  classical
  induction k generalizing ex p with
  | zero => rfl
  | succ k ih =>
    cases ex <;> simp only [quantified,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
      not_exists,Classical.not_forall]
    · exact exists_congr (fun j => ih (ex:=true) (fun t => p (j::t)))
    · exact forall_congr' (fun j => ih (ex:=false) (fun t => p (j::t)))

/-- Evaluate a *given* transcript. At most one successor is visited per block;
    an invalid choice loses for the side which made that choice. -/
def Policy.replay (P : Policy) (d : Nat) (s : Node) : List (Fin (2^(2*d))) → Bool
  | [] => (P.stop s).getD false
  | j::rest => match P.stop s with
    | some b => b
    | none => match P.child d s j.val with
      | none => false
      | some t => !P.replay d t rest

theorem Policy.replay_correct (P : Policy) (h : Bounded d s) :
    quantified true (2*d) s.size (fun t => P.replay d s t=true) ↔ P.answer s.size s=true := by
  generalize e : s.size=m
  induction m generalizing s with
  | zero =>
    have he : s.hand=[] := List.length_eq_zero_iff.1 (by dsimp [Node.size] at e; omega)
    obtain ⟨b,hb⟩ := P.empty s he
    simp [quantified,Policy.replay,Policy.answer,hb]
  | succ m ih =>
    cases halt : P.stop s with
    | some b =>
      calc
        _ ↔ quantified true (2*d) (m+1) (fun _ => b=true) :=
          quantified_congr (fun t => by cases t <;> simp [Policy.replay,halt])
        _ ↔ _ := by rw [quantified_const]; simp [Policy.answer,halt]
    | none =>
      have fullrec := P.full_answer h
      rw [←e,←fullrec]; rw [e]
      simp only [quantified,if_true,Policy.estimate,halt,List.any_eq_true,List.mem_range]
      have branch (j : Fin (2^(2*d))) :
          quantified false (2*d) m (fun t => P.replay d s (j::t)=true) ↔
          (match P.child d s j.val with | none => false | some t => !P.answer t.size t)=true := by
        cases ch : P.child d s j.val with
        | none =>
          apply Iff.trans (quantified_congr (b:=fun _ => false=true) (fun t => by rw [Policy.replay,halt,ch]))
          exact quantified_const _
        | some t =>
          have facts := P.child_facts ch h
          have et : t.size=m := by omega
          calc
            _ ↔ quantified false (2*d) m (fun r => ¬P.replay d t r=true) :=
                  quantified_congr (fun r => by simp only [Policy.replay,halt,ch]; cases P.replay d t r <;> decide)
            _ ↔ ¬quantified true (2*d) m (fun r => P.replay d t r=true) :=
                  quantified_dual (ex:=true) _
            _ ↔ _ := by change _ ↔ (!P.answer t.size t)=true; rw [ih facts.2 et,et]; cases P.answer m t <;> decide
      constructor
      · rintro ⟨j,win⟩; exact ⟨j.val,j.isLt,(branch j).1 win⟩
      · rintro ⟨j,hj,win⟩
        exact ⟨⟨j,hj⟩,(branch ⟨j,hj⟩).2 win⟩

end GardenSearch

/-! ## PureNumbers -/

namespace DyadicGarden
open SuitedGame GardenFormula
open NormalGarden (pick_sum)

def reversePos (s : Pos) : Pos := ⟨s.ow,s.op,s.hs⟩

/-- Options of a disjunctive sum of pure dyadics, written on a common grid.
    A zero numerator is allowed and has no move. Both lists are relative to turn. -/
inductive NumStep (d : Nat) : List Nat → List Nat → List Nat → List Nat → Prop
  | down {ow op rest m} : Pick m ow rest → 0<m →
      NumStep d ow op op (leftNum d m::rest)
  | up {ow op rest m v} : Pick m op rest → rightNum d m=some v →
      NumStep d ow op (v::rest) ow

theorem number_drops (h : NumStep d ow op nextOwn nextOpp) :
    (nextOpp.sum : Int)-nextOwn.sum < (ow.sum : Int)-op.sum := by
  cases h with
  | down p pos => have a := pick_sum p; have b := (left_bounds d _ pos).1; simp only [List.sum_cons]; omega
  | up p cut => have a := pick_sum p; have b := (right_bounds cut).1; simp only [List.sum_cons]; omega

private theorem twice (xs : List Nat) (even : ∀ x∈xs,x%2=0) :
    (xs.map (·/2)).map (2*·)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := even x (.head _)
    have t := ih (fun y hy => even y (.tail _ hy))
    simp only [List.map_cons,t,List.cons.injEq,and_true]; omega

private theorem double_sum (xs : List Nat) : (xs.map (2*·)).sum=2*xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem double_step (h : NumStep d ow op a b) :
    NumStep (d+1) (ow.map (2*·)) (op.map (2*·)) (a.map (2*·)) (b.map (2*·)) := by
  cases h with
  | @down rest m p pos =>
    have k := NumStep.down (d:=d+1) (op:=op.map (2*·)) (pick_map (fun x : Nat => 2*x) p) (show 0<2*m by omega)
    simpa [leftNum,Nat.mul_div_cancel_left _ (by decide : 0<2)] using k
  | up p h =>
    exact .up (pick_map (2*·) p) (by simp [rightNum,h,Nat.mul_div_cancel_left _ (by decide : 0<2)])

theorem number_can_reduce (d : Nat) (ow op : List Nat) (pos : op.sum<ow.sum) :
    ∃ a b, NumStep d ow op a b ∧ a.sum≤b.sum := by
  induction d generalizing ow op with
  | zero =>
    have nonzero : ∃ m∈ow,0<m := by
      apply Classical.byContradiction; intro hn
      have all : ∀ m∈ow,m=0 := by intro m hm; apply Classical.byContradiction; intro hn'; exact hn ⟨m,hm,by omega⟩
      have sumz (xs : List Nat) (h : ∀ m∈xs,m=0) : xs.sum=0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [h x (.head _),ih (fun y hy => h y (.tail _ hy))]
      have zero := sumz ow all
      omega
    obtain ⟨m,hm,hp⟩ := nonzero
    have pick := pick_erase hm
    have h := pick_sum pick
    exact ⟨_,_,.down pick hp,by simp only [List.sum_cons,leftNum]; omega⟩
  | succ d ih =>
    by_cases a : ∃ m∈ow,m%2≠0
    · obtain ⟨m,hm,odd⟩ := a
      have pick := pick_erase hm
      have h := pick_sum pick
      exact ⟨_,_,.down pick (by omega),by simp [leftNum,odd]; omega⟩
    by_cases b : ∃ m∈op,m%2≠0
    · obtain ⟨m,hm,odd⟩ := b
      have pick := pick_erase hm
      have h := pick_sum pick
      exact ⟨_,_,.up (v:=m+1) pick (by simp [rightNum,odd]),by simp only [List.sum_cons]; omega⟩
    have a' := twice ow (fun m hm => Classical.byContradiction (fun no => a ⟨m,hm,no⟩))
    have b' := twice op (fun m hm => Classical.byContradiction (fun no => b ⟨m,hm,no⟩))
    let lo := ow.map (·/2); let lp := op.map (·/2)
    have e1 : 2*lo.sum=ow.sum := (double_sum _).symm.trans (congrArg List.sum a')
    have e2 : 2*lp.sum=op.sum := (double_sum _).symm.trans (congrArg List.sum b')
    obtain ⟨s,t,m,h⟩ := ih lo lp (by omega)
    have hh := double_step m
    dsimp only [lo,lp] at hh
    rw [a',b'] at hh
    exact ⟨_,_,hh,by simp [double_sum]; omega⟩


/-- Height-zero stems are pure numbers. Keep them as individual summands in
    the move relation, so that a numerical cancellation is a theorem. -/
structure Mixed where
  garden : Pos
  ownNums : List Nat
  oppNums : List Nat

inductive MixedMove (d : Nat) : Mixed → Mixed → Prop
  | garden {s t ow op} : Move (gridRules d) s t → MixedMove d ⟨s,ow,op⟩ ⟨t,op,ow⟩
  | num {s ow op a b} : NumStep d ow op a b → MixedMove d ⟨s,ow,op⟩ ⟨reversePos s,a,b⟩

def numRank (d : Nat) (ls : List Nat) := (ls.map (birth d)).sum
def mixedRank (d : Nat) (s : Mixed) := (numRank d s.ownNums+numRank d s.oppNums,rank (gridRules d) s.garden)

private theorem num_rank_lt (h : NumStep d ow op a b) : numRank d a+numRank d b<numRank d ow+numRank d op := by
  cases h with
  | down p pos =>
    have b := pick_sum (pick_map (birth d) p)
    have lt := (left_bounds d _ pos).2
    simp only [numRank,List.map_cons,List.sum_cons]; omega
  | up p cut =>
    have b := pick_sum (pick_map (birth d) p)
    have lt := (right_bounds cut).2
    simp only [numRank,List.map_cons,List.sum_cons]; omega

private theorem mix_lt (h : MixedMove d s t) :
    Prod.Lex (·<·) (Prod.Lex (·<·) (Prod.Lex (·<·) (·<·))) (mixedRank d t) (mixedRank d s) := by
  cases h with
  | garden m =>
    dsimp only [mixedRank]; rw [Nat.add_comm (numRank _ _) (numRank _ _)]; exact .right _ (decreases m)
  | num m => exact .left _ _ (num_rank_lt m)

def MixedWin (d : Nat) (s : Mixed) := ∃ t, ∃ _ : MixedMove d s t, ¬MixedWin d t
termination_by mixedRank d s
decreasing_by exact mix_lt ‹_›

theorem mixed_win_iff (d : Nat) (s : Mixed) : MixedWin d s ↔ ∃ t, MixedMove d s t ∧ ¬MixedWin d t := by
  rw [MixedWin]; simp only [exists_prop]

private theorem reverse_can_move {R s t} (h : Move R s t) : ∃ u, Move R (reversePos s) u := by
  cases h with
  | bare p hv => exact ⟨_,.bare p hv⟩
  | opp p hv => exact ⟨_,.own p hv⟩
  | own p hv => exact ⟨_,.opp p hv⟩
  | fade p _ | shrink p _ => exact ⟨_,.opp p (Nat.zero_le _)⟩
  | grow p _ => exact ⟨_,.own p (Nat.zero_le _)⟩

/-- Positive numerical total wins for its owner against every garden.
    At total zero the player to move has precisely the original garden outcome. -/
theorem pure_numbers (d : Nat) (s : Mixed) :
    MixedWin d s ↔ s.oppNums.sum<s.ownNums.sum ∨
      (s.ownNums.sum=s.oppNums.sum ∧ Win (gridRules d) s.garden) := by
  apply (invImage (mixedRank d) Prod.instWellFoundedRelation).wf.induction s
  intro s ih
  rcases s with ⟨g,ow,op⟩
  simp only [mixed_win_iff d ⟨g,ow,op⟩]
  constructor
  · rintro ⟨t,m,no⟩
    have bad := mt (ih t (mix_lt m)).2 no
    cases m with
    | garden mv =>
      dsimp only at bad ⊢
      by_cases eq : ow.sum=op.sum
      · right; refine ⟨eq,(win_iff _ _).2 ⟨_,mv,fun w => bad (Or.inr ⟨eq.symm,w⟩)⟩⟩
      · exact Or.inl (by by_cases h : ow.sum<op.sum; exact False.elim (bad (Or.inl h)); omega)
    | num mv =>
      have lt := number_drops mv
      apply Or.inl
      simp only at bad ⊢
      by_cases cmp : op.sum<ow.sum
      · exact cmp
      · exact False.elim (bad (Or.inl (by omega)))
  · intro yes
    rcases yes with pos|⟨eq,w⟩
    · by_cases mover : ∃ t, Move (gridRules d) g t
      · obtain ⟨t,mv⟩ := mover
        let m : MixedMove d ⟨g,ow,op⟩ ⟨t,op,ow⟩ := .garden mv
        exact ⟨_,m,fun w => by have h := (ih _ (mix_lt m)).1 w; dsimp only at h; omega⟩
      · have rev : ¬Win (gridRules d) (reversePos g) := by
          intro w; obtain ⟨t,m,_⟩ := (win_iff _ _).1 w
          have h := reverse_can_move m
          cases g; exact mover h
        obtain ⟨a,b,step,ab⟩ := number_can_reduce d ow op pos
        let m : MixedMove d ⟨g,ow,op⟩ ⟨reversePos g,a,b⟩ := .num step
        exact ⟨_,m,fun w => ((ih _ (mix_lt m)).1 w).elim (fun h => (Nat.not_lt_of_ge ab) h)
          (fun h => rev h.2)⟩
    · obtain ⟨t,mv,no⟩ := (win_iff _ _).1 w
      let m : MixedMove d ⟨g,ow,op⟩ ⟨t,op,ow⟩ := .garden mv
      exact ⟨_,m,fun w => ((ih _ (mix_lt m)).1 w).elim (fun h => (Nat.not_lt_of_ge (show op.sum≤ow.sum by omega)) h)
        (fun h => no h.2)⟩

end DyadicGarden

/-! ## Certifier -/

namespace DyadicGarden
open GardenSearch Hackengarden NormalGarden

/-- A counted list scan. The predicate cost is supplied by its own evaluator. -/
def someTest (f : α → Work Bool) : List α → Work Bool
  | [] => ⟨false,1⟩
  | a::as => let x := f a; if x.value then ⟨true,x.ticks+2⟩
               else let r := someTest f as; ⟨r.value,x.ticks+r.ticks+2⟩

theorem some_test (f : α→Work Bool) (xs : List α) (bound : ∀ a∈xs,(f a).ticks≤c) :
    (someTest f xs).value=xs.any (fun a => (f a).value) ∧
      (someTest f xs).ticks≤1+xs.length*(c+2) := by
  induction xs with
  | nil => simp [someTest]
  | cons a xs ih =>
    have t := ih (fun b hb => bound b (.tail _ hb))
    have cost := bound a (.head _)
    cases v : (f a).value <;> simp [someTest,v,t.1,Nat.succ_mul] <;> omega

def lengthT : List α → Work Nat
  | [] => ⟨0,1⟩
  | _::as => let r := lengthT as; ⟨r.value+1,r.ticks+1⟩

private theorem length_T (xs : List α) : (lengthT xs).value=xs.length ∧ (lengthT xs).ticks=xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => simp [lengthT,ih.1,ih.2]

/-- Decode the two fields of each card and compare their magnitudes. The
    charge covers divisions by powers of two, remainders and comparisons
    on words of at most d bits. These are shifts, low-bit extraction and
    lexicographic comparison on binary words. -/
def weakTest (k d x y : Nat) : Work Bool := ⟨decide (Weaker (unpack k x) (unpack k y)),12*(d+1)⟩

def stopTest (k d : Nat) (s : Node) : Work (Option Bool) :=
  let n := lengthT s.hand
  let m := lengthT s.other
  let face := someTest (fun x =>
    let r := someTest (fun y => let z := weakTest k d x y; ⟨!z.value,z.ticks+1⟩) s.other
    ⟨!r.value,r.ticks+1⟩) s.hand
  let result := if n.value<m.value then some true else if m.value+1<n.value then some false
    else if s.hand=[] then some (decide (0<s.score))
    else if n.value=m.value ∧ face.value=true then some true else none
  ⟨result,n.ticks+m.ticks+face.ticks+4*(n.value+m.value+d+2)⟩

private theorem face_test (k d : Nat) (ps bs : List Nat) :
    let r := someTest (fun x =>
      let r := someTest (fun y => let z := weakTest k d x y; ⟨!z.value,z.ticks+1⟩) bs
      ⟨!r.value,r.ticks+1⟩) ps
    r.value=facing (ps.map (unpack k)) (bs.map (unpack k)) ∧
    r.ticks ≤ 1+ps.length*(4+bs.length*(12*(d+1)+3)) := by
  let bad (x y : Nat) : Work Bool := ⟨!(weakTest k d x y).value,(weakTest k d x y).ticks+1⟩
  let good (x : Nat) : Work Bool := let t := someTest (bad x) bs; ⟨!t.value,t.ticks+1⟩
  have sub (x : Nat) := some_test (bad x) bs (c:=12*(d+1)+1) (fun _ _ => Nat.le_refl _)
  have g (x : Nat) : (good x).ticks≤2+bs.length*(12*(d+1)+3) := by
    have h := (sub x).2; change (someTest (bad x) bs).ticks+1≤_; exact Nat.le_trans (Nat.succ_le_succ h) (by rw [show 12*(d+1)+1+2=12*(d+1)+3 by omega]; omega)
  have outer := some_test good ps (fun x _ => g x)
  change (someTest good ps).value=_ ∧ _≤_
  constructor
  · rw [outer.1]
    simp only [facing,List.any_map,List.all_map,Function.comp_def]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    apply exists_congr; intro x
    apply and_congr_right; intro _
    change (!(someTest (bad x) bs).value)=true ↔ _
    rw [(sub x).1]; simp [bad,weakTest]
  · change (someTest good ps).ticks≤_
    simpa only [show 2+bs.length*(12*(d+1)+3)+2=4+bs.length*(12*(d+1)+3) by omega] using outer.2

theorem stop_test (k d : Nat) (s : Node) :
    (stopTest k d s).value=(policy k).stop s ∧
    (stopTest k d s).ticks ≤ 12+4*d+5*s.hand.length+5*s.other.length+
      s.hand.length*(4+s.other.length*(12*(d+1)+3)) := by
  have n := length_T s.hand
  have m := length_T s.other
  have f := face_test k d s.hand s.other
  constructor
  · simp only [stopTest,policy,terminal,n.1,m.1,f.1,List.length_map,List.map_eq_nil_iff]
  · simp only [stopTest,n.1,m.1,n.2,m.2]
    dsimp only at f
    omega


def removeT (d p : Nat) : List Nat → Work (Option (List Nat))
  | [] => ⟨none,1⟩
  | a::as => if p=a then ⟨some as,d+3⟩ else
    let r := removeT d p as
    ⟨r.value.map (a::·),r.ticks+d+3⟩

private theorem remove_T (d p : Nat) (xs : List Nat) :
    (removeT d p xs).value=(if p∈xs then some (xs.erase p) else none) ∧
    (removeT d p xs).ticks ≤ 1+xs.length*(d+3) := by
  induction xs with
  | nil => simp [removeT]
  | cons a xs ih =>
    by_cases same : p=a
    · subst a; simp [removeT,Nat.succ_mul]; omega
    · by_cases mem : p∈xs <;> simp [removeT,same,Ne.symm same,mem,ih.1,Nat.succ_mul] <;> omega

def childTest (k d : Nat) (s : Node) (j : Nat) : Work (Option Node) :=
  let (p,v) := choice d j
  let r := removeT d p s.hand
  let result := if v≤p/2^k then r.value.map (fun xs => (⟨s.other,xs,v ^^^ s.score⟩ : Node)) else none
  ⟨result,r.ticks+12*(d+k+1)⟩

theorem child_test (k d : Nat) (s : Node) (j : Nat) :
    (childTest k d s j).value=(policy k).child d s j ∧
    (childTest k d s j).ticks≤1+s.hand.length*(d+3)+12*(d+k+1) := by
  have r := remove_T d (j/2^d) s.hand
  constructor
  · by_cases h : j%2^d≤(j/2^d)/2^k <;> by_cases i : j/2^d∈s.hand <;>
      simp [childTest,Policy.child,policy,choice,r.1,i,h]
  · dsimp only [childTest,choice]; omega

def transcriptTest (k d : Nat) (s : Node) : List (Fin (2^(2*d))) → Work Bool
  | [] => let z := stopTest k d s; ⟨z.value.getD false,z.ticks+2⟩
  | j::js =>
    let z := stopTest k d s
    match z.value with
    | some b => ⟨b,z.ticks+2⟩
    | none =>
      let r := childTest k d s j.val
      match r.value with
      | none => ⟨false,z.ticks+r.ticks+4⟩
      | some t => let a := transcriptTest k d t js; ⟨!a.value,z.ticks+r.ticks+a.ticks+5⟩

def stageBound (n d k : Nat) := 20+4*d+10*n+
  n*(4+n*(12*(d+1)+3)) + n*(d+3)+12*(d+k+1)

theorem transcript_test (k : Nat) (s : Node) (bound : Bounded d s) (len : s.size≤n)
    (js : List (Fin (2^(2*d)))) :
    (transcriptTest k d s js).value=(policy k).replay d s js ∧
    (transcriptTest k d s js).ticks≤(js.length+1)*stageBound n d k := by
  induction js generalizing s with
  | nil =>
    have z := stop_test k d s
    have l : s.hand.length≤n ∧ s.other.length≤n := by dsimp [Node.size] at len; omega
    have a := Nat.mul_le_mul l.1 (Nat.add_le_add_left (Nat.mul_le_mul_right (12*(d+1)+3) l.2) 4)
    simp only [transcriptTest,Policy.replay,z.1,true_and,List.length_nil,Nat.zero_add,Nat.one_mul,stageBound]
    omega
  | cons j js ih =>
    have z := stop_test k d s
    have r := child_test k d s j
    have l : s.hand.length≤n ∧ s.other.length≤n := by dsimp [Node.size] at len; omega
    have a := Nat.mul_le_mul l.1 (Nat.add_le_add_left (Nat.mul_le_mul_right (12*(d+1)+3) l.2) 4)
    have b := Nat.mul_le_mul_right (d+3) l.1
    have ticks : (stopTest k d s).ticks+(childTest k d s j).ticks+5≤stageBound n d k := by unfold stageBound; omega
    cases hz : (policy k).stop s with
    | some b =>
      simp only [transcriptTest,Policy.replay,z.1,hz,true_and,List.length_cons,Nat.succ_mul]
      omega
    | none =>
      cases hc : (policy k).child d s j with
      | none =>
        simp only [transcriptTest,Policy.replay,z.1,hz,r.1,hc,true_and,List.length_cons,Nat.succ_mul]; omega
      | some t =>
        have facts := (policy k).child_facts hc bound
        have child := ih t facts.2 (by omega)
        simp only [transcriptTest,Policy.replay,z.1,hz,r.1,hc,child.1,true_and,List.length_cons,Nat.succ_mul]
        simp only [Nat.succ_mul] at child
        omega

/-- A prenex bit-choice characterization and a polynomially bounded deterministic
    transcript evaluator. Every quantifier binds exactly two packed word widths. -/
theorem alternating_input (s : Input) :
    let n := inputBits s
    let d := cardWidth s
    let k := magWidth s
    let root := packedRoot s
    (Win (gridRules (grid s)) (position s) ↔ quantified true (2*d) root.size (fun js =>
      (transcriptTest k d root js).value=true)) ∧
    root.size*(2*d)≤6*n*n ∧
    ∀ js, js.length=root.size →
      (transcriptTest k d root js).ticks≤(n+1)*stageBound n (3*n) (2*n) := by
  dsimp only
  have bounds := root_fits s
  have test := transcript_test (magWidth s) (packedRoot s) bounds.1 bounds.2
  have d : cardWidth s=3*inputBits s := by dsimp [cardWidth,magWidth]; omega
  refine ⟨?_,?_,?_⟩
  · rw [←input_correct,←packed_answer,←Policy.replay_correct _ bounds.1]
    apply quantified_congr; intro js; rw [(test js).1]
  · rw [d,show 2*(3*inputBits s)=6*inputBits s by omega,Nat.mul_comm (packedRoot s).size]
    exact Nat.mul_le_mul_left _ bounds.2
  · intro js h
    have b := (test js).2
    rw [←d]
    apply Nat.le_trans b (Nat.mul_le_mul_right _ ?_)
    rw [h]; omega

end DyadicGarden

/-! ## BitFormula -/

namespace GardenQBF

/-- Free Boolean formulas. Inputs are numbered by move block and bit position. -/
inductive Expr where
  | lit (b : Bool)
  | atom (r j : Nat)
  | neg (a : Expr)
  | conj (a b : Expr)
  | disj (a b : Expr)
  | xor (a b : Expr)
deriving Repr

abbrev Env := Nat → Nat → Bool

def Expr.eval (v : Env) : Expr → Bool
  | .lit b => b
  | .atom r j => v r j
  | .neg a => !(a.eval v)
  | .conj a b => a.eval v && b.eval v
  | .disj a b => a.eval v || b.eval v
  | .xor a b => Bool.xor (a.eval v) (b.eval v)

def Expr.size : Expr → Nat
  | .lit _ | .atom _ _ => 1
  | .neg a => a.size+1
  | .conj a b | .disj a b | .xor a b => a.size+b.size+1

def anyE (xs : List Expr) := xs.foldr Expr.disj (.lit false)
def allE (xs : List Expr) := xs.foldr Expr.conj (.lit true)

theorem any_eval (v : Env) (xs : List Expr) : (anyE xs).eval v=xs.any (Expr.eval v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [anyE,List.foldr_cons,Expr.eval,List.any_cons]; rw [←ih]; rfl

theorem all_eval (v : Env) (xs : List Expr) : (allE xs).eval v=xs.all (Expr.eval v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allE,List.foldr_cons,Expr.eval,List.all_cons]; rw [←ih]; rfl

def bits (n : Nat) (f : Nat→Expr) := (List.range n).map f

def word (v : Env) (n : Nat) (f : Nat→Expr) := Hackengarden.readNat ((bits n f).map (Expr.eval v))

theorem word_digit (v : Env) (n : Nat) (f : Nat→Expr) :
    word v n f<2^n ∧ ∀ j<n,(word v n f).testBit j=(f j).eval v := by
  have aux (xs : List Bool) : Hackengarden.readNat xs<2^xs.length ∧
      ∀ j<xs.length,(Hackengarden.readNat xs).testBit j=xs[j]?.getD false := by
    induction xs with
    | nil => simp [Hackengarden.readNat]
    | cons b bs ih =>
      constructor
      · have h := ih.1; cases b <;> simp [Hackengarden.readNat,Nat.pow_succ] <;> omega
      · intro j hj
        cases j with
        | zero => cases b <;> simp [Hackengarden.readNat,Nat.testBit_zero]
        | succ j =>
          have h := ih.2 j (by simpa using hj)
          cases b <;> simp [Hackengarden.readNat,Nat.testBit_succ,Nat.add_mul_div_left, Nat.mul_comm,
            Nat.add_comm,h] <;> simpa [show (1+Hackengarden.readNat bs*2)/2=Hackengarden.readNat bs by omega] using h
  have h := aux ((bits n f).map (Expr.eval v))
  refine ⟨by simpa [word,bits] using h.1,?_⟩
  intro j hj
  have hh := h.2 j (by simpa [bits] using hj)
  simpa [word,bits,List.getElem?_eq_getElem (show j<(List.range n).length by simpa using hj)] using hh

/-- Compare a symbolic, little-endian word with a fixed constant. -/
def leWord (f : Nat→Expr) (x : Nat) : Nat→Expr
  | 0 => .lit true
  | n+1 => if x.testBit n then .disj (.neg (f n)) (leWord f x n)
            else .conj (.neg (f n)) (leWord f x n)

theorem le_word (v : Env) (f : Nat→Expr) (x n : Nat) (small : x<2^n) :
    (leWord f x n).eval v=true ↔ word v n f≤x := by
  have helper (n y x : Nat) (sy : y<2^n) (sx : x<2^n) (hv : ∀ j<n,y.testBit j=(f j).eval v) :
      (leWord f x n).eval v=true ↔ y≤x := by
    induction n generalizing x y with
    | zero => simp [leWord,Expr.eval] at *; omega
    | succ n ih =>
      let a := y%2^n
      let b := x%2^n
      have ha := Nat.mod_lt y (Nat.two_pow_pos n)
      have hb := Nat.mod_lt x (Nat.two_pow_pos n)
      have lo : (leWord f x n).eval v=(leWord f b n).eval v := by
        have aux (k : Nat) (hk : k≤n) : leWord f x k=leWord f b k := by
          induction k with
          | zero => rfl
          | succ k ik =>
            have e : b.testBit k=x.testBit k := by simp [b,Nat.testBit_mod_two_pow,show k<n by omega]
            simp [leWord,e,ik (by omega : k≤n)]
        rw [aux n (Nat.le_refl _)]
      have sub := ih a b ha hb (fun j hj => by simpa [a,Nat.testBit_mod_two_pow,hj] using hv j (by omega))
      have bit := hv n (Nat.lt_succ_self _)
      have hxy (z : Nat) (hm : z<2^(n+1)) : z=(if z.testBit n then 2^n else 0)+z%2^n := by
        have quot : z/2^n<2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2 (by simpa [Nat.pow_succ,Nat.mul_comm] using hm)
        have split := Nat.div_add_mod z (2^n)
        have eq : z.testBit n=decide (z/2^n%2=1) := XorBounds.bit_div_mod z n
        cases q : z/2^n with
        | zero => simp [eq,q] at split ⊢; omega
        | succ k =>
          have kk : k=0 := by omega
          subst k; simp [eq,q] at split ⊢; omega
      have yy := hxy y sy; have xx := hxy x sx
      cases byy : y.testBit n <;> cases bxx : x.testBit n <;>
        simp only [leWord,bxx,if_false,if_true,Expr.eval,←bit,byy,lo,Bool.not_true,Bool.not_false,
          Bool.false_and,Bool.true_and,Bool.true_or,Bool.false_or,Bool.false_eq_true,sub,a,b] <;>
        simp only [byy,bxx,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at yy xx ⊢
      · exact (show y=y%2^n from yy) ▸ (show x=x%2^n from xx) ▸ Iff.rfl
      · exact ⟨fun _ => yy ▸ xx ▸ Nat.le_trans (Nat.le_of_lt ha) (Nat.le_add_right _ _),fun _ => trivial⟩
      · exact ⟨False.elim,fun h => (Nat.not_le_of_gt (show x<y from calc x=x%2^n := xx
                                                             _ < 2^n := hb
                                                             _ ≤ y := yy ▸ Nat.le_add_right _ _)) h⟩
      · refine Iff.trans (show y%2^n≤x%2^n ↔ 2^n+y%2^n≤2^n+x%2^n from Nat.add_le_add_iff_left.symm) ?_
        rw [←yy,←xx]
  have h := word_digit v n f
  exact helper n _ x h.1 small h.2

end GardenQBF

/-! ## NumberedCards -/

namespace GardenQBF
open DyadicGarden GardenSearch NormalGarden GardenFormula SuitedGame XorBounds

def cardPolicy (decode : Nat→Flower) (le : ∀ p,(decode p).mask≤p) : Policy where
  mask p := (decode p).mask
  mask_le := le
  stop s := terminal (s.hand.map decode) (s.other.map decode) s.score
  empty s h := by cases o : s.other <;> simp [h,o,terminal]

/-- Multiple numbered cards may denote the same flower. Choosing any one of
    these occurrences is a legitimate normal-play cut. -/
theorem card_answer (dec : Nat→Flower) (le : ∀ p,(dec p).mask≤p) (R : Rules)
    (ps bs hs : List Nat) (dis : Separate (ps.map dec) (bs.map dec)) :
    let s : Node := ⟨ps,bs,nim hs⟩
    (cardPolicy dec le).answer s.size s=true ↔ Win R ⟨ps.map dec,bs.map dec,hs⟩ := by
  dsimp only [Node.size]
  generalize e : ps.length+bs.length=n
  induction n generalizing ps bs hs with
  | zero =>
    have a : ps=[] := List.length_eq_zero_iff.1 (by omega)
    have b : bs=[] := List.length_eq_zero_iff.1 (by omega)
    subst ps; subst bs; simp [Policy.answer,cardPolicy,terminal,DyadicGarden.bare_iff]; omega
  | succ n ih =>
    rw [terminal_rule R dis hs,Policy.answer]
    change (match terminal _ _ _ with | some b => b | none => _) = true ↔ _
    cases t : terminal (ps.map dec) (bs.map dec) (nim hs) with
    | some => rfl
    | none =>
      simp only [List.any_eq_true,any_spec,Bool.not_eq_true',Bool.eq_false_iff]
      have child (p : Nat) (hp : p∈ps) (v : Nat) :
          (cardPolicy dec le).answer n ⟨bs,ps.erase p,v ^^^ nim hs⟩=true ↔
          Win R ⟨bs.map dec,(ps.erase p).map dec,v::hs⟩ := by
        have cut := pick_erase hp
        have len := cut.length
        apply ih _ _ (v::hs) _ (by omega)
        intro b hb f hf eq
        exact dis f ((pick_perm (pick_map dec cut)).mem_iff.2 (.tail _ hf)) b hb eq.symm
      constructor
      · rintro ⟨p,hp,v,hv,lose⟩
        exact ⟨_,_,v,pick_map dec (pick_erase hp),hv,fun w => lose ((child p hp v).2 w)⟩
      · rintro ⟨f,rs,v,cut,hv,lose⟩
        obtain ⟨p,ns,cp,rfl,rfl⟩ := pick_map_inv dec cut
        have hp := (pick_perm cp).mem_iff.2 (.head _)
        refine ⟨p,hp,v,hv,fun w => lose ?_⟩
        have perm := ((List.perm_cons_erase hp).symm.trans (pick_perm cp)).cons_inv
        exact (reorder (.refl _) (perm.map dec) (.refl _)).1 ((child p hp v).1 w)

def tagCards (b : Nat) (ps : List Nat) (start : Nat := 0) : List Nat :=
  match ps with
  | [] => []
  | p::xs => block b p start :: tagCards b xs (start+1)

theorem tag_spec (ps : List Nat) (h : start+ps.length≤2^b) :
    (tagCards b ps start).map (· / 2^b)=ps ∧
    (tagCards b ps start).Nodup ∧
    ∀ p∈tagCards b ps start, start≤p%2^b ∧ p%2^b<start+ps.length := by
  induction ps generalizing start with
  | nil => simp [tagCards]
  | cons a ps ih =>
    simp only [List.length_cons] at h
    have small : start<2^b := by omega
    have t := ih (start:=start+1) (by omega)
    have mod := block_mod b a start small
    have different : block b a start∉tagCards b ps (start+1) := by
      intro mem; have z := (t.2.2 _ mem).1; omega
    refine ⟨by simp [tagCards,block_div _ _ _ small,t.1],
      List.nodup_cons.2 ⟨different,t.2.1⟩,?_⟩
    intro p hp; rcases List.mem_cons.1 hp with rfl|mem
    · simp [mod]
    · have z := t.2.2 _ mem; simp only [List.length_cons]; omega

def taggedDecode (k b p : Nat) := unpack k (p/2^b)
def taggedLe (k b p : Nat) : (taggedDecode k b p).mask≤p := Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)

def taggedRoot (s : Input) : Node :=
  let a := packedRoot s
  ⟨tagCards (inputBits s) a.hand,tagCards (inputBits s) a.other,a.score⟩

private theorem tag_room (s : Input) : (packedRoot s).hand.length≤2^(inputBits s) ∧
    (packedRoot s).other.length≤2^(inputBits s) := by
  have h := (root_fits s).2
  have power := Nat.lt_two_pow_self (n:=inputBits s)
  dsimp only [Node.size] at h; omega

theorem tagged_bounds (s : Input) :
    let n := inputBits s
    let root := taggedRoot s
    root.hand.Nodup ∧ root.other.Nodup ∧ root.size≤n ∧ Bounded (4*n) root := by
  have a := tag_spec (packedRoot s).hand (b:=inputBits s) (start:=0) (by simpa using (tag_room s).1)
  have b := tag_spec (packedRoot s).other (b:=inputBits s) (start:=0) (by simpa using (tag_room s).2)
  have ht := congrArg List.length a.1
  have hb := congrArg List.length b.1
  simp only [List.length_map] at ht hb
  have bounds := root_fits s
  have widen : cardWidth s≤4*inputBits s := by dsimp [cardWidth,magWidth]; omega
  have fit (xs : List Nat) (old : BareWrapper.Small (cardWidth s) (xs.map (·/2^(inputBits s)))) :
      BareWrapper.Small (4*inputBits s) xs := by
    intro p hp
    have h := old _ (List.mem_map_of_mem hp)
    have eq : 4*inputBits s=cardWidth s+inputBits s := by dsimp [cardWidth,magWidth]; omega
    rw [eq,Nat.pow_add,←Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact h
  exact ⟨a.2.1,b.2.1,by dsimp [taggedRoot,Node.size]; rw [ht,hb]; exact bounds.2,
    fit _ (a.1 ▸ bounds.1.1),fit _ (b.1 ▸ bounds.1.2.1),
    Nat.lt_of_lt_of_le bounds.1.2.2 (Nat.pow_le_pow_right (by decide) widen)⟩


theorem tagged_correct (s : Input) :
    let root := taggedRoot s
    let d := taggedDecode (magWidth s) (inputBits s)
    (cardPolicy d (taggedLe _ _)).answer root.size root=true ↔
      Win (gridRules (grid s)) (position s) := by
  have a := tag_spec (packedRoot s).hand (b:=inputBits s) (start:=0) (by simpa using (tag_room s).1)
  have b := tag_spec (packedRoot s).other (b:=inputBits s) (start:=0) (by simpa using (tag_room s).2)
  let d := taggedDecode (magWidth s) (inputBits s)
  have ma : (taggedRoot s).hand.map d=(survivors s).1 :=
    (List.map_map ..).symm.trans ((congrArg (List.map (unpack (magWidth s))) a.1).trans (root_decoded s).1)
  have mb : (taggedRoot s).other.map d=(survivors s).2 :=
    (List.map_map ..).symm.trans ((congrArg (List.map (unpack (magWidth s))) b.1).trans (root_decoded s).2)
  obtain ⟨sep,fs,pa,pb⟩ := cancel_spec (position s).op (position s).ow
  have dis : Separate ((taggedRoot s).hand.map d) ((taggedRoot s).other.map d) := by rw [ma,mb]; exact sep
  have q := card_answer d (taggedLe _ _) (gridRules (grid s)) _ _ s.heaps dis
  rw [ma,mb] at q
  exact q.trans (cancel_pairs (s:=⟨(survivors s).1,(survivors s).2,s.heaps⟩) (t:=position s)
    ⟨fs,[],pa,pb,by simp [position]⟩).symm

end GardenQBF

/-! ## ReverseMatrix -/

namespace GardenQBF
open GardenSearch DyadicGarden XorBounds NormalGarden

theorem word_unique (v : Env) (f : Nat→Expr) (small : x<2^d)
    (h : ∀ i<d,(f i).eval v=x.testBit i) : word v d f=x := by
  have w := word_digit v d f
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j<d
  · rw [w.2 j hj,h j hj]
  · have ex (z : Nat) (hz : z<2^d) : z.testBit j=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ex _ w.1,ex _ small]

def keyE (d r x : Nat) := allE (bits d (fun j =>
  if x.testBit j then .atom r (d+j) else .neg (.atom r (d+j))))

theorem key_eval (v : Env) (a : Fin (2^(2*d))) (h : ∀ j<2*d,v r j=a.val.testBit j) (hx : x<2^d) :
    (keyE d r x).eval v=true ↔ a.val/2^d=x := by
  have q : a.val/2^d<2^d := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2
    (by simpa [show 2*d=d+d by omega,Nat.pow_add] using a.isLt)
  have digit (i : Nat) (hi : i<d) : v r (d+i)=(a.val/2^d).testBit i := by
    rw [h _ (by omega),Nat.testBit_div_two_pow]; simp [Nat.add_comm]
  simp only [keyE,all_eval,bits,List.all_map,List.all_eq_true,List.mem_range,Function.comp_def]
  constructor
  · intro m; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i<d
    · have z := m i hi
      cases e : x.testBit i <;> simp [e,Expr.eval,digit i hi] at z <;> simp_all
    · have p : 2^d≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q p),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx p)]
  · rintro rfl i hi
    cases e : (a.val/2^d).testBit i <;> simp [e,Expr.eval,digit i hi]

theorem cut_word (v : Env) (a : Fin (2^(2*d))) (h : ∀ j<2*d,v r j=a.val.testBit j) :
    word v d (Expr.atom r)=a.val%2^d := by
  apply word_unique _ _ (Nat.mod_lt _ (Nat.two_pow_pos d))
  intro i hi; simp [Expr.eval,h i (by omega),Nat.testBit_mod_two_pow,hi]

def present (ps : List Nat) (f : Nat→Expr) (v : Env) := ps.filter fun p => (f p).eval v
def removeE (d r : Nat) (f : Nat→Expr) (p : Nat) := Expr.conj (f p) (.neg (keyE d r p))
def updateScore (r : Nat) (f : Nat→Expr) (j : Nat) := Expr.xor (.atom r j) (f j)
def scoreE (d : Nat) (f : Nat→Expr) := anyE (bits d f)

theorem score_eval (v : Env) (d : Nat) (f : Nat→Expr) :
    (scoreE d f).eval v=true ↔ 0<word v d f := by
  simp only [scoreE,any_eval,bits,List.any_map,List.any_eq_true,List.mem_range,Function.comp_def]
  have w := word_digit v d f
  constructor
  · rintro ⟨j,hj,on⟩
    have b := (w.2 j hj).trans on
    cases e : word v d f with
    | zero => simp [e] at b
    | succ => omega
  · intro pos
    apply Classical.byContradiction; intro no
    have z : word v d f=0 := by
      apply word_unique _ _ (Nat.two_pow_pos _)
      intro i hi; cases e : (f i).eval v with
      | false => simp
      | true => exact False.elim (no ⟨i,hi,e⟩)
    omega

private theorem update_word (v : Env) (a : Fin (2^(2*d))) (h : ∀ j<2*d,v r j=a.val.testBit j) (f : Nat→Expr) :
    word v d (updateScore r f)=a.val%2^d ^^^ word v d f := by
  have w := word_digit v d f
  apply word_unique _ _ (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos d)) w.1)
  intro j hj
  simp [updateScore,Expr.eval,Nat.testBit_xor,Nat.testBit_mod_two_pow,hj,w.2 j hj,h j (by omega)]

private theorem remove_eval (v : Env) (a : Fin (2^(2*d))) (h : ∀ j<2*d,v r j=a.val.testBit j)
    (ps : List Nat) (nd : ps.Nodup) (small : BareWrapper.Small d ps) (f : Nat→Expr) :
    present ps (removeE d r f) v=(present ps f v).erase (a.val/2^d) := by
  have unique : (present ps f v).Nodup := nd.filter (fun p => (f p).eval v)
  have filt : present ps (removeE d r f) v=(present ps f v).filter (fun p => decide (p≠a.val/2^d)) := by
    rw [present,present,List.filter_filter]
    apply List.filter_congr; intro p hp
    have z := key_eval v a h (small p hp)
    by_cases eq : p=a.val/2^d
    · subst p; have k := z.2 rfl; simp [removeE,Expr.eval,k]
    · have k : (keyE d r p).eval v=false := Bool.eq_false_iff.2 (fun t => eq (z.1 t).symm)
      simp [removeE,Expr.eval,k,eq]
  rw [filt]
  generalize e : present ps f v=xs at unique ⊢
  clear e
  induction xs with
  | nil => rfl
  | cons p ls ih =>
    by_cases eq : p=a.val/2^d
    · subst p; have absent := (List.nodup_cons.1 unique).1
      simp only [List.filter_cons,List.erase_cons_head,show decide (a.val/2^d ≠ a.val/2^d)=false from decide_eq_false (fun h => h rfl),decide_false,if_false,Bool.false_eq_true]
      apply List.filter_eq_self.2; intro x hx; exact decide_eq_true (fun e => absent (e ▸ hx))
    · have tail := (List.nodup_cons.1 unique).2
      have be : (p == (a.val/2^d))=false := by simpa using eq
      simp only [List.filter_cons,decide_eq_true eq,if_true,List.erase_cons_tail (Bool.eq_false_iff.1 be),ih tail]

def faceE (dec : Nat→Flower) (ps bs : List Nat) (f g : Nat→Expr) :=
  anyE (ps.map fun p => .conj (f p) (allE (bs.map fun b =>
    if Weaker (dec p) (dec b) then .lit true else .neg (g b))))

theorem face_eval (v : Env) (dec : Nat→Flower) (ps bs : List Nat) (f g : Nat→Expr) :
    (faceE dec ps bs f g).eval v = facing ((present ps f v).map dec) ((present bs g v).map dec) := by
  apply Bool.eq_iff_iff.2
  simp only [faceE,any_eval,List.any_map,List.any_eq_true,Function.comp_def,Expr.eval,Bool.and_eq_true,
    all_eval,List.all_map,List.all_eq_true,facing,present,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,on,all⟩
    refine ⟨p,⟨hp,on⟩,?_⟩
    rintro b ⟨hb,active⟩
    have z := all b hb
    by_cases w : Weaker (dec p) (dec b)
    · exact w
    · simp [w,Expr.eval,active] at z
  · rintro ⟨p,⟨hp,on⟩,all⟩
    refine ⟨p,hp,on,?_⟩; intro b hb
    by_cases w : Weaker (dec p) (dec b)
    · simp [w,Expr.eval]
    · have off : (g b).eval v=false := Bool.eq_false_iff.2 (fun on => w (all b ⟨hb,on⟩))
      simp [w,Expr.eval,off]


def legalE (dec : Nat→Flower) (d r : Nat) (ps : List Nat) (f : Nat→Expr) :=
  anyE (ps.map fun p => .conj (f p) (.conj (keyE d r p) (leWord (.atom r) (dec p).mask d)))

private theorem legal_eval (dec : Nat→Flower) (le : ∀ p,(dec p).mask≤p)
    (v : Env) (a : Fin (2^(2*d))) (h : ∀ j<2*d,v r j=a.val.testBit j) (ps : List Nat)
    (small : BareWrapper.Small d ps) (f : Nat→Expr) :
    (legalE dec d r ps f).eval v=true ↔ a.val/2^d∈present ps f v ∧ a.val%2^d≤(dec (a.val/2^d)).mask := by
  simp only [legalE,any_eval,List.any_map,List.any_eq_true,Function.comp_def,Expr.eval,Bool.and_eq_true,present,List.mem_filter]
  constructor
  · rintro ⟨p,hp,active,key,cut⟩
    have eq := (key_eval v a h (small p hp)).1 key
    rw [eq]
    have c := (le_word v _ _ _ (Nat.lt_of_le_of_lt (le _) (small _ hp))).1 cut
    rw [cut_word v a h] at c
    exact ⟨⟨hp,active⟩,c⟩
  · rintro ⟨⟨hp,active⟩,cut⟩
    exact ⟨_,hp,active,(key_eval v a h (small _ hp)).2 rfl,
      (le_word v _ _ _ (Nat.lt_of_le_of_lt (le _) (small _ hp))).2 (by rwa [cut_word v a h])⟩

/-- The final matrix is an ordinary Boolean expression on the bits of the
    entire transcript. The sole recursive subexpression appears exactly once. -/
def build (dec : Nat→Flower) (d : Nat) : Nat → Nat → Nat → Nat → List Nat → List Nat →
    (Nat→Expr) → (Nat→Expr) → (Nat→Expr) → Expr
  | 0,_,_,_,_,_,_,_,x => scoreE d x
  | k+1,r,n,m,ps,bs,f,g,x =>
    if n<m then .lit true else if m+1<n then .lit false else if n=0 then scoreE d x else
      let rest := build dec d k (r+1) m (n-1) bs ps g (removeE d r f) (updateScore r x)
      let step := Expr.conj (legalE dec d r ps f) (.neg rest)
      if n=m then .disj (faceE dec ps bs f g) step else step

def Matches (v : Env) (d : Nat) (r : Nat) : List (Fin (2^(2*d))) → Prop
  | [] => True
  | j::js => (∀ i<2*d,v r i=j.val.testBit i) ∧ Matches v d (r+1) js

def node (v : Env) (d : Nat) (ps bs : List Nat) (f g x : Nat→Expr) : Node :=
  ⟨present ps f v,present bs g v,word v d x⟩

theorem build_eval (dec : Nat→Flower) (le : ∀ p,(dec p).mask≤p) (v : Env) (d : Nat)
    (js : List (Fin (2^(2*d)))) (r : Nat) (ps bs : List Nat) (f g x : Nat→Expr)
    (ndp : ps.Nodup) (ndb : bs.Nodup) (sp : BareWrapper.Small d ps) (sb : BareWrapper.Small d bs)
    (mtc : Matches v d r js) (count : js.length=(present ps f v).length+(present bs g v).length) :
    (build dec d js.length r (present ps f v).length (present bs g v).length ps bs f g x).eval v =
      (cardPolicy dec le).replay d (node v d ps bs f g x) js := by
  induction js generalizing r ps bs f g x with
  | nil =>
    have p : present ps f v=[] := List.length_eq_zero_iff.1 (by simp only [List.length_nil] at count; omega)
    have b : present bs g v=[] := List.length_eq_zero_iff.1 (by simp only [List.length_nil] at count; omega)
    simp only [List.length_nil,build,Policy.replay,node,cardPolicy,p,b,terminal,List.map_nil,Nat.lt_irrefl,
      if_false,decide_true,if_true,Option.getD_some]
    exact Bool.eq_iff_iff.2 ((score_eval ..).trans (by simp))
  | cons j js ih =>
    let P := cardPolicy dec le
    let s := node v d ps bs f g x
    let n := (present ps f v).length
    let m := (present bs g v).length
    let childE := build dec d js.length (r+1) m (n-1) bs ps g (removeE d r f) (updateScore r x)
    let step := Expr.conj (legalE dec d r ps f) (.neg childE)
    have stage : step.eval v = (match P.child d s j.val with | none => false | some t => !P.replay d t js) := by
      have legal := legal_eval dec le v j mtc.1 ps sp f
      by_cases ok : j.val/2^d∈present ps f v ∧ j.val%2^d≤(dec (j.val/2^d)).mask
      · have on := legal.2 ok
        have er := remove_eval v j mtc.1 ps ndp sp f
        have xv := update_word v j mtc.1 x
        have len := (GardenFormula.pick_erase ok.1).length
        have num : (present ps (removeE d r f) v).length=n-1 := by rw [er]; dsimp [n]; omega
        have next := ih (r+1) bs ps g (removeE d r f) (updateScore r x) ndb ndp sb sp mtc.2
          (by rw [er]; simp only [List.length_cons] at count; omega)
        rw [num] at next
        have same : P.child d s j.val=some (node v d bs ps g (removeE d r f) (updateScore r x)) := by
          simp only [P,s,Policy.child,choice,node,cardPolicy,ok,true_and,if_true,er,xv]
        simp only [step,Expr.eval,on,Bool.true_and,same]
        exact congrArg (!·) next
      · have off := Bool.eq_false_iff.2 (fun a => ok (legal.1 a))
        have none : P.child d s j.val=none := by simp [P,s,Policy.child,cardPolicy,choice,node,ok]
        simp [step,Expr.eval,off,none]
    change (if n<m then Expr.lit true else if m+1<n then .lit false else if n=0 then scoreE d x else
      if n=m then .disj (faceE dec ps bs f g) step else step).eval v =
      (match P.stop s with | some b => b | none => match P.child d s j.val with
        | none => false | some t => !P.replay d t js)
    rw [←stage]
    have term : P.stop s= (if n<m then some true else if m+1<n then some false else if n=0 then
        some (decide (0<word v d x)) else if n=m ∧ (faceE dec ps bs f g).eval v=true then some true else none) := by
      simp only [P,s,n,m,cardPolicy,node,terminal,List.length_map,List.map_eq_nil_iff,List.length_eq_zero_iff,face_eval]
    rw [term]
    by_cases h : n<m
    · simp [h,Expr.eval]
    by_cases hn : m+1<n
    · simp [h,hn,Expr.eval]
    rw [if_neg h,if_neg h,if_neg hn,if_neg hn]
    by_cases z : n=0
    · rw [if_pos z,if_pos z]
      exact Bool.eq_iff_iff.2 ((score_eval ..).trans (by simp))
    rw [if_neg z,if_neg z]
    by_cases eq : n=m <;> cases fe : (faceE dec ps bs f g).eval v <;> simp [h,hn,z,eq,fe,Expr.eval]


end GardenQBF

/-! ## Reverse -/

namespace GardenQBF
open GardenSearch DyadicGarden

def environment (bs : List (Fin (2^w))) : Env := fun r i => ((bs[r]?.map Fin.val).getD 0).testBit i

private theorem env_matches (js : List (Fin (2^(2*d)))) : Matches (environment js) d 0 js := by
  have aux (v : Env) (r : Nat) (ls : List (Fin (2^(2*d))))
      (h : ∀ t, ∀ ht : t<ls.length, ∀ j<2*d, v (r+t) j=ls[t].val.testBit j) : Matches v d r ls := by
    induction ls generalizing r with
    | nil => trivial
    | cons a ls ih =>
      constructor
      · intro i hi; simpa using h 0 (by simp) i hi
      · apply ih; intro t ht j hj
        simpa only [Nat.add_assoc,Nat.add_comm 1 t,List.getElem_cons_succ] using
          h (t+1) (by simpa using ht) j hj
  apply aux; intro t ht j _
  simp [environment,List.getElem?_eq_getElem ht]

theorem quantified_length {p q : List (Fin (2^w))→Prop} (h : ∀ t, t.length=k → (p t ↔ q t)) :
    quantified ex w k p ↔ quantified ex w k q := by
  induction k generalizing p q ex with
  | zero => exact h [] rfl
  | succ k ih =>
    cases ex <;> simp only [quantified,Bool.false_eq_true,if_false,if_true]
    · exact forall_congr' (fun j => ih (fun t ht => h (j::t) (by simp [ht])))
    · exact exists_congr (fun j => ih (fun t ht => h (j::t) (by simp [ht])))

/-- A standard prenex quantified Boolean formula in equal-width blocks,
    starting existentially and alternating thereafter. -/
structure Formula where
  width : Nat
  blocks : Nat
  matrix : Expr

def Formula.True (q : Formula) :=
  quantified true q.width q.blocks (fun js => q.matrix.eval (environment js)=true)

def fromGarden (s : Input) : Formula :=
  let root := taggedRoot s
  let d := 4*inputBits s
  ⟨2*d,root.size,build (taggedDecode (magWidth s) (inputBits s)) d root.size 0
    root.hand.length root.other.length root.hand root.other
    (fun _ => .lit true) (fun _ => .lit true) (fun j => .lit (root.score.testBit j))⟩

/-- Reverse reduction for all short dyadic gardens to an explicit Boolean
    formula tree. The terminal predicate has been expanded into Boolean gates. -/
theorem garden_iff_qbf (s : Input) :
    Win (gridRules (grid s)) (position s) ↔ (fromGarden s).True := by
  let root := taggedRoot s
  let d := 4*inputBits s
  let dec := taggedDecode (magWidth s) (inputBits s)
  let P := cardPolicy dec (taggedLe _ _)
  have b := tagged_bounds s
  have into := (tagged_correct s).symm
  apply into.trans ((P.replay_correct b.2.2.2).symm.trans ?_)
  apply quantified_length
  intro js len
  let v := environment js
  let active : Nat→Expr := fun _ => .lit true
  let score : Nat→Expr := fun i => .lit (root.score.testBit i)
  have pa (ls : List Nat) : present ls active v=ls := by simp [present,active,Expr.eval]
  have sa : word v d score=root.score := word_unique v score b.2.2.2.2.2 (fun _ _ => rfl)
  have h := build_eval dec (taggedLe _ _) v d js 0 root.hand root.other active active score
    b.1 b.2.1 b.2.2.2.1 b.2.2.2.2.1 (env_matches js) (by rw [pa,pa]; exact len)
  rw [pa,pa] at h
  have eqn : node v d root.hand root.other active active score=root := by
    simp only [node,pa,sa]
  rw [eqn,len] at h
  exact Iff.of_eq (congrArg (·=true) h.symm)

end GardenQBF

/-! ## FormulaSize -/

namespace GardenQBF
open GardenSearch DyadicGarden

private theorem fold_bound (xs : List Expr) (h : ∀ a∈xs,a.size≤M) :
    (anyE xs).size≤1+xs.length*(M+1) ∧ (allE xs).size≤1+xs.length*(M+1) := by
  induction xs with
  | nil => simp [anyE,allE,Expr.size]
  | cons a xs ih =>
    have ha := h a (.head _)
    have t := ih (fun b hb => h b (.tail _ hb))
    change a.size+(anyE xs).size+1≤_ ∧ a.size+(allE xs).size+1≤_
    simp only [List.length_cons,Nat.succ_mul]; omega

private theorem any_map_bound (xs : List α) (f : α→Expr) (h : ∀ a∈xs,(f a).size≤M) :
    (anyE (xs.map f)).size≤1+xs.length*(M+1) := by
  have z := (fold_bound (xs.map f) (fun a ha => by obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha; exact h b hb)).1
  simpa only [List.length_map] using z

private theorem all_map_bound (xs : List α) (f : α→Expr) (h : ∀ a∈xs,(f a).size≤M) :
    (allE (xs.map f)).size≤1+xs.length*(M+1) := by
  have z := (fold_bound (xs.map f) (fun a ha => by obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha; exact h b hb)).2
  simpa only [List.length_map] using z

theorem key_size (d r x) : (keyE d r x).size≤1+3*d := by
  have h := all_map_bound (List.range d) (M:=2) (fun j => if x.testBit j then Expr.atom r (d+j) else .neg (.atom r (d+j)))
    (fun j _ => by dsimp only; split <;> simp [Expr.size])
  simpa [keyE,bits,Nat.mul_comm] using h

theorem compare_size (d r x) : (leWord (.atom r) x d).size≤1+3*d := by
  induction d with
  | zero => simp [leWord,Expr.size]
  | succ d ih => simp only [leWord]; split <;> simp only [Expr.size] <;> omega

def scoreBudget (d M : Nat) := 1+d*(M+1)
def faceBudget (N M : Nat) := 1+N*(M+(1+N*(M+2))+2)
def legalBudget (N d M : Nat) := 1+N*(M+2*(1+3*d)+3)
def matrixStage (N d M : Nat) := 8+scoreBudget d M+faceBudget N M+legalBudget N d M
def allowance (d : Nat) := 3*d+4

private theorem score_size (d : Nat) (h : ∀ j<d,(x j).size≤M) : (scoreE d x).size≤scoreBudget d M := by
  have z := any_map_bound (List.range d) x (fun j hj => h j (List.mem_range.1 hj))
  simpa [scoreE,bits,scoreBudget] using z

private theorem face_size (dec : Nat→Flower) (ps bs : List Nat) (lp : ps.length≤N) (lb : bs.length≤N)
    (h : ∀ p∈ps,(f p).size≤M) (g' : ∀ p∈bs,(g p).size≤M) :
    (faceE dec ps bs f g).size≤faceBudget N M := by
  have sub (p : Nat) : (allE (bs.map fun b =>
      if Weaker (dec p) (dec b) then Expr.lit true else .neg (g b))).size ≤ 1+N*(M+2) := by
    have z := all_map_bound bs (M:=M+1) (fun b =>
        if Weaker (dec p) (dec b) then Expr.lit true else .neg (g b))
      (fun b hb => by have z := g' b hb; dsimp only; split <;> simp only [Expr.size] <;> omega)
    exact Nat.le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _)
  have z := any_map_bound ps (M:=M+(1+N*(M+2))+1) (fun p =>
    Expr.conj (f p) (allE (bs.map fun b => if Weaker (dec p) (dec b) then .lit true else .neg (g b))))
    (fun p hp => Nat.succ_le_succ (Nat.add_le_add (h p hp) (sub p)))
  exact Nat.le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_right _ lp) _)

private theorem legal_size (dec : Nat→Flower) (ps : List Nat) (lp : ps.length≤N)
    (h : ∀ p∈ps,(f p).size≤M) : (legalE dec d r ps f).size≤legalBudget N d M := by
  have z := any_map_bound ps (M:=M+2*(1+3*d)+2) (fun p =>
    Expr.conj (f p) (.conj (keyE d r p) (leWord (.atom r) (dec p).mask d)))
    (fun p hp => by have a := h p hp; have b := key_size d r p; have c := compare_size d r (dec p).mask
                    simp only [Expr.size]; omega)
  exact Nat.le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_right _ lp) _)

theorem matrix_bound (dec : Nat→Flower) (k r n m : Nat) (ps bs : List Nat) (f g x : Nat→Expr)
    (lp : ps.length≤N) (lb : bs.length≤N)
    (hf : ∀ p∈ps,(f p).size+k*allowance d≤M)
    (hg : ∀ p∈bs,(g p).size+k*allowance d≤M)
    (hx : ∀ j<d,(x j).size+k*allowance d≤M) :
    (build dec d k r n m ps bs f g x).size≤(k+1)*matrixStage N d M := by
  induction k generalizing r n m ps bs f g x with
  | zero =>
    have s := score_size d (M:=M) (by simpa using hx)
    simp only [build,Nat.zero_add,Nat.one_mul,matrixStage]; omega
  | succ k ih =>
    simp only [Nat.succ_mul] at hf hg hx
    have pf (p : Nat) (hp : p∈ps) : (f p).size≤M := by have a := hf p hp; omega
    have pg (p : Nat) (hp : p∈bs) : (g p).size≤M := by have a := hg p hp; omega
    have px (j : Nat) (hj : j<d) : (x j).size≤M := by have a := hx j hj; omega
    have nf (p : Nat) (hp : p∈ps) : (removeE d r f p).size+k*allowance d≤M := by
      have a := hf p hp; have b := key_size d r p
      simp only [removeE,Expr.size]; unfold allowance at *; omega
    have nx (j : Nat) (hj : j<d) : (updateScore r x j).size+k*allowance d≤M := by
      have a := hx j hj; simp only [updateScore,Expr.size]; unfold allowance at *; omega
    have ng (p : Nat) (hp : p∈bs) : (g p).size+k*allowance d≤M := by have a := hg p hp; omega
    have rest := ih (r+1) m (n-1) bs ps g (removeE d r f) (updateScore r x) lb lp ng nf nx
    have s := score_size d px
    have a := face_size dec ps bs lp lb pf pg
    have b := legal_size (d:=d) (r:=r) dec ps lp pf
    have cost : 1≤matrixStage N d M ∧
        scoreBudget d M≤matrixStage N d M ∧
        faceBudget N M+legalBudget N d M+3≤matrixStage N d M := by unfold matrixStage; omega
    rw [build]
    simp only [Nat.succ_mul]; simp only [Nat.succ_mul] at rest
    split <;> first | simp only [Expr.size]; omega | skip
    split <;> first | simp only [Expr.size]; omega | skip
    split <;> first | omega | skip
    split <;> simp only [Expr.size] <;> omega

/-- A degree-five bound for the expanded formula tree, before any sharing or
    conversion to CNF. Both the number and width of its blocks are linear. -/
theorem reverse_size (s : Input) :
    let N := inputBits s
    let d := 4*N
    let M := 1+N*allowance d
    let q := fromGarden s
    q.blocks≤N ∧ q.width=8*N ∧ q.matrix.size≤(N+1)*matrixStage N d M := by
  let root := taggedRoot s
  let n := inputBits s
  let d := 4*n
  let M := 1+n*allowance d
  have b := (tagged_bounds s).2.2.1
  change root.size≤n at b
  have lp : root.hand.length≤n ∧ root.other.length≤n := by dsimp [Node.size] at b; omega
  have mul := Nat.mul_le_mul_right (allowance d) b
  have cap : 1+root.size*allowance d≤M := Nat.add_le_add_left mul _
  have h := matrix_bound (taggedDecode (magWidth s) n) root.size 0 root.hand.length root.other.length _ _
    (fun _ => Expr.lit true) (fun _ => Expr.lit true) (fun i => Expr.lit (root.score.testBit i))
    lp.1 lp.2 (fun _ _ => cap) (fun _ _ => cap) (fun _ _ => cap)
  exact ⟨b,by change 2*(4*n)=8*n; omega,Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.succ_le_succ b))⟩

end GardenQBF

/-! ## LinearQBF -/

namespace GardenQBF
open GardenSearch DyadicGarden Hackengarden

/-- A true flag is an existential quantifier and a false flag is universal. -/
def single : List Bool → (List Bool→Prop) → Prop
  | [],p => p []
  | ex::es,p => if ex then ∃ b : Bool,single es (fun t => p (b::t))
                else ∀ b : Bool,single es (fun t => p (b::t))

def blockPrefix (w : Nat) (ex : Bool) : Nat→List Bool
  | 0 => []
  | k+1 => List.replicate w ex ++ blockPrefix w (!ex) k

def flatten (rows : List (Fin (2^w))) := rows.flatMap (fun a => writeWord w a.val)

theorem single_congr {p q : List Bool→Prop} (h : ∀ t,t.length=flags.length → (p t↔q t)) :
    single flags p ↔ single flags q := by
  induction flags generalizing p q with
  | nil => exact h [] rfl
  | cons e es ih =>
    cases e <;> simp only [single,Bool.false_eq_true,if_false,if_true]
    · exact forall_congr' (fun a => ih (fun t ht => h (a::t) (by simp [ht])))
    · exact exists_congr (fun a => ih (fun t ht => h (a::t) (by simp [ht])))

theorem block_single (w : Nat) (e : Bool) (tail : List Bool) (p : List Bool→Prop) :
    single (List.replicate w e++tail) p ↔ if e then
      ∃ xs : List Bool,xs.length=w ∧ single tail (fun t => p (xs++t))
      else ∀ xs : List Bool,xs.length=w → single tail (fun t => p (xs++t)) := by
  induction w generalizing p with
  | zero =>
    cases e <;> simp
  | succ w ih =>
    rw [List.replicate_succ,List.cons_append,single]
    cases e with
    | false =>
      simp only [Bool.false_eq_true,if_false] at *
      constructor
      · intro h xs len
        cases xs with
        | nil => simp at len
        | cons a ls => exact (ih _).1 (h a) ls (by simpa using len)
      · intro h a; apply (ih _).2; intro xs hx; exact h (a::xs) (by simp [hx])
    | true =>
      simp only [if_true] at *
      constructor
      · rintro ⟨a,hh⟩; obtain ⟨xs,hx,g⟩ := (ih _).1 hh
        exact ⟨a::xs,by simp [hx],g⟩
      · rintro ⟨xs,hx,g⟩; cases xs with
        | nil => simp at hx
        | cons a ls => exact ⟨a,(ih _).2 ⟨ls,by simpa using hx,g⟩⟩

private theorem all_words (xs : List Bool) :
    readNat xs<2^xs.length ∧ writeWord xs.length (readNat xs)=xs := by
  induction xs with
  | nil => simp [readNat,writeWord]
  | cons a xs ih =>
    cases a <;> simp [readNat,writeWord,Nat.pow_succ,Nat.add_mul_div_left,ih.2]
    all_goals have h := ih.1; first | omega | exact ⟨by omega,by simpa [show (1+2*readNat xs)/2=readNat xs by omega] using ih.2⟩

theorem flatten_quantifiers (ex : Bool) (w k : Nat) (p : List Bool→Prop) :
    quantified ex w k (fun js => p (flatten js)) ↔ single (blockPrefix w ex k) p := by
  induction k generalizing ex p with
  | zero => rfl
  | succ k ih =>
    rw [blockPrefix,block_single,quantified]
    cases ex with
    | false =>
      simp only [Bool.false_eq_true,if_false,Bool.not_false]
      constructor
      · intro h bs len; obtain ⟨lt,back⟩ := all_words bs
        let j : Fin (2^w) := ⟨readNat bs,len ▸ lt⟩
        have e : writeWord w j.val=bs := len ▸ back
        have z := (ih true (fun t => p (writeWord w j.val++t))).1 (h j)
        rwa [e] at z
      · intro h j; exact (ih true _).2 (h (writeWord w j.val) (word_size ..))
    | true =>
      simp only [if_true,Bool.not_true]
      constructor
      · rintro ⟨j,h⟩
        exact ⟨_,word_size w j.val,(ih false (fun t => p (writeWord w j.val++t))).1 h⟩
      · rintro ⟨bs,len,h⟩; obtain ⟨lt,back⟩ := all_words bs
        let j : Fin (2^w) := ⟨readNat bs,len ▸ lt⟩
        have e : writeWord w j.val=bs := len ▸ back
        apply Exists.intro j
        apply (ih false (fun t => p (writeWord w j.val++t))).2
        rwa [e]

private theorem written_bit (n x j : Nat) (h : j<n) : (writeWord n x)[j]?.getD false=x.testBit j := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [writeWord,Nat.testBit_zero]
    | succ j => simpa [writeWord,Nat.testBit_succ] using ih (x/2) j (by omega)

private theorem flat_bit (rows : List (Fin (2^w))) (j : Nat) (hj : j<w) (r : Nat) :
    (flatten rows)[r*w+j]?.getD false=environment rows r j := by
  induction rows generalizing r with
  | nil => simp [flatten,environment]
  | cons a as ih =>
    cases r with
    | zero =>
      simp only [flatten,List.flatMap_cons,Nat.zero_mul,Nat.zero_add,environment,List.getElem?_cons_zero,
        Option.map_some,Option.getD_some]
      rw [List.getElem?_append_left (by simpa [word_size] using hj),written_bit _ _ _ hj]
      rfl
    | succ r =>
      change (writeWord w a.val ++ flatten as)[(r+1)*w+j]?.getD false=environment as r j
      have l : (writeWord w a.val).length≤(r+1)*w+j := by rw [word_size,Nat.succ_mul]; omega
      rw [List.getElem?_append_right l,word_size,Nat.succ_mul,show r*w+w+j-w=r*w+j by omega,ih]

/-- Every matrix variable has a single index into a list of individual
    quantifiers. Out-of-range input wires are compiled to the constant false. -/
def linear (blocks w : Nat) : Expr→Expr
  | .lit b => .lit b
  | .atom r j => if r<blocks ∧ j<w then .atom 0 (r*w+j) else .lit false
  | .neg a => .neg (linear blocks w a)
  | .conj a b => .conj (linear blocks w a) (linear blocks w b)
  | .disj a b => .disj (linear blocks w a) (linear blocks w b)
  | .xor a b => .xor (linear blocks w a) (linear blocks w b)

def valuation (xs : List Bool) : Env := fun _ i => xs[i]?.getD false

private theorem linear_eval (e : Expr) (js : List (Fin (2^w))) (n : Nat) (hn : js.length=n) :
    (linear n w e).eval (valuation (flatten js))=e.eval (environment js) := by
  induction e with
  | lit => rfl
  | neg _ ih => simp [linear,Expr.eval,ih]
  | conj _ _ a b | disj _ _ a b | xor _ _ a b => simp [linear,Expr.eval,a,b]
  | atom r j =>
    by_cases hr : r<n
    · by_cases hj : j<w
      · simp [linear,hr,hj,Expr.eval,valuation,flat_bit js j hj]
      · have e := List.getElem?_eq_getElem (l:=js) (show r<js.length by omega)
        have big : js[r].val<2^j := Nat.lt_of_lt_of_le js[r].isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [linear,hj,Expr.eval,environment,e,Nat.testBit_lt_two_pow big]
    · have no := List.getElem?_eq_none (l:=js) (show js.length≤r by omega)
      simp [linear,hr,Expr.eval,environment,no]

def singleTruth (q : Formula) := single (blockPrefix q.width true q.blocks)
  (fun xs => (linear q.blocks q.width q.matrix).eval (valuation xs)=true)

theorem ordinary_qbf (q : Formula) : q.True ↔ singleTruth q := by
  unfold Formula.True singleTruth
  rw [←flatten_quantifiers]
  apply quantified_length
  intro js hj
  rw [linear_eval _ _ _ hj]

theorem ordinary_reverse (s : Input) : Win (gridRules (grid s)) (position s) ↔ singleTruth (fromGarden s) :=
  (garden_iff_qbf s).trans (ordinary_qbf _)

end GardenQBF

/-! ## Tseitin -/

namespace GardenQBF
open GardenSearch DyadicGarden

def Flat (m : Nat) : Expr→Prop
  | .lit _ => True
  | .atom r j => r=0 ∧ j<m
  | .neg a => Flat m a
  | .conj a b | .disj a b | .xor a b => Flat m a ∧ Flat m b

theorem linear_flat (e : Expr) (n w : Nat) : Flat (n*w) (linear n w e) := by
  induction e with
  | lit => trivial
  | atom r j =>
    simp only [linear]; split
    next h =>
      have le := Nat.mul_le_mul_right w (show r+1≤n by omega)
      rw [Nat.succ_mul] at le; exact ⟨rfl,by omega⟩
    next => trivial
  | neg _ h => exact h
  | conj _ _ a b | disj _ _ a b | xor _ _ a b => exact ⟨a,b⟩

theorem linear_size (e : Expr) (n w : Nat) : (linear n w e).size=e.size := by
  induction e with
  | lit => rfl
  | atom r j => simp only [linear]; split <;> rfl
  | neg _ h => simp [linear,Expr.size,h]
  | conj _ _ a b | disj _ _ a b | xor _ _ a b => simp [linear,Expr.size,a,b]

theorem prefix_length (w k : Nat) (e : Bool) : (blockPrefix w e k).length=k*w := by
  induction k generalizing e with
  | zero => simp [blockPrefix]
  | succ k ih => simp [blockPrefix,ih,Nat.succ_mul,Nat.add_comm]

structure Lit where
  idx : Nat
  pos : Bool
deriving Repr, DecidableEq

abbrev Clause := List Lit
abbrev CNF := List Clause

def Sat (cs : CNF) (u : Nat→Bool) := ∀ c∈cs,∃ l∈c,u l.idx=l.pos

structure Gate where
  out : Nat
  a : Nat
  b : Nat
  op : Bool→Bool→Bool

def Gate.holds (g : Gate) (u : Nat→Bool) := u g.out=g.op (u g.a) (u g.b)
def Gate.clause (g : Gate) (a b : Bool) : Clause := [⟨g.a,!a⟩,⟨g.b,!b⟩,⟨g.out,g.op a b⟩]
def Gate.clauses (g : Gate) := [g.clause false false,g.clause false true,g.clause true false,g.clause true true]

private theorem clause_eval (g : Gate) (u : Nat→Bool) (a b : Bool) :
    (∃ l∈g.clause a b,u l.idx=l.pos) ↔ u g.a=a → u g.b=b → u g.out=g.op a b := by
  simp only [Gate.clause,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp]
  cases a <;> cases b <;> cases u g.a <;> cases u g.b <;> simp_all

theorem gate_cnf (g : Gate) (u : Nat→Bool) : Sat g.clauses u ↔ g.holds u := by
  constructor
  · intro h
    have all (a b : Bool) : g.clause a b∈g.clauses := by cases a <;> cases b <;> simp [Gate.clauses]
    exact (clause_eval g u _ _).1 (h _ (all (u g.a) (u g.b))) rfl rfl
  · intro h c hc
    simp only [Gate.clauses,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;>
      exact (clause_eval g u _ _).2 (fun ha hb => by simpa only [Gate.holds,ha,hb] using h)

def gateList (i : Nat) : Expr→List Gate
  | .lit b => [⟨i,i,i,fun _ _ => b⟩]
  | .atom _ j => [⟨i,j,j,fun a _ => a⟩]
  | .neg a => ⟨i,i+1,i+1,fun b _ => !b⟩ :: gateList (i+1) a
  | .conj a b => ⟨i,i+1,i+1+a.size,(· && ·)⟩ :: (gateList (i+1) a ++ gateList (i+1+a.size) b)
  | .disj a b => ⟨i,i+1,i+1+a.size,(· || ·)⟩ :: (gateList (i+1) a ++ gateList (i+1+a.size) b)
  | .xor a b => ⟨i,i+1,i+1+a.size,Bool.xor⟩ :: (gateList (i+1) a ++ gateList (i+1+a.size) b)

def traceBits (u : Nat→Bool) (e : Expr) : List Bool :=
  let val := e.eval (fun _ j => u j)
  match e with
  | .lit _ | .atom _ _ => [val]
  | .neg a => val::traceBits u a
  | .conj a b | .disj a b | .xor a b => val::(traceBits u a++traceBits u b)

theorem trace_size (u : Nat→Bool) (e : Expr) : (traceBits u e).length=e.size := by
  induction e <;> simp_all [traceBits,Expr.size]

theorem gate_count (e : Expr) (i : Nat) : (gateList i e).length=e.size := by
  induction e generalizing i <;> simp_all [gateList,Expr.size]

theorem trace_head (u : Nat→Bool) (e : Expr) : (traceBits u e)[0]?=some (e.eval (fun _ j => u j)) := by
  cases e <;> rfl

theorem gate_sound (e : Expr) (i : Nat) (u : Nat→Bool) (h : ∀ g∈gateList i e,g.holds u) :
    u i=e.eval (fun _ j => u j) := by
  induction e generalizing i with
  | lit | atom => exact h _ (.head _)
  | neg a ih =>
    have v := h _ (.head _); change u i= !u (i+1) at v
    exact v.trans (congrArg (!·) (ih _ (fun g hg => h g (.tail _ hg))))
  | conj a b ha hb | disj a b ha hb | xor a b ha hb =>
    have l := ha (i+1) (fun g hg => h g (.tail _ (List.mem_append_left _ hg)))
    have r := hb (i+1+a.size) (fun g hg => h g (.tail _ (List.mem_append_right _ hg)))
    have v := h _ (.head _)
    simp only [Gate.holds,l,r] at v; exact v

/-- The gate variables occupy one contiguous block after all original variables. -/
theorem gate_complete (e : Expr) (i : Nat) (u v : Nat→Bool) (flat : Flat m e)
    (orig : ∀ j<m,u j=v j) (assigned : ∀ j<e.size,(traceBits v e)[j]?=some (u (i+j))) :
    ∀ g∈gateList i e,g.holds u := by
  have head := assigned 0 (by cases e <;> simp [Expr.size])
  rw [trace_head,Nat.add_zero,Option.some.injEq] at head
  induction e generalizing i with
  | lit b => intro g hg; simp [gateList] at hg; subst g; exact head.symm
  | atom r j => intro g hg; simp [gateList] at hg; subst g; exact head.symm.trans (orig j flat.2).symm
  | neg a ih =>
    intro g hg
    have down (j : Nat) (hj : j<a.size) : (traceBits v a)[j]?=some (u (i+1+j)) := by
      have t := assigned (j+1) (by dsimp [Expr.size]; omega)
      simpa [traceBits,Nat.add_assoc,Nat.add_comm 1 j] using t
    have mem := List.mem_cons.1 hg
    rcases mem with rfl|h
    · have t := down 0 (by cases a <;> simp [Expr.size])
      rw [trace_head,Nat.add_zero,Option.some.injEq] at t
      exact head.symm.trans (congrArg (!·) t)
    · exact ih (i+1) flat down (by simpa [trace_head] using down 0 (by cases a <;> simp [Expr.size])) _ h
  | conj a b ha hb | disj a b ha hb | xor a b ha hb =>
    have l (j : Nat) (hj : j<a.size) : (traceBits v a)[j]?=some (u (i+1+j)) := by
      have t := assigned (j+1) (by dsimp [Expr.size]; omega)
      simpa only [traceBits,List.getElem?_cons_succ,List.getElem?_append_left (show j<(traceBits v a).length by simpa [trace_size] using hj),
        Nat.add_assoc,Nat.add_comm 1 j] using t
    have r (j : Nat) (hj : j<b.size) : (traceBits v b)[j]?=some (u (i+1+a.size+j)) := by
      have t := assigned (a.size+j+1) (by dsimp [Expr.size]; omega)
      have bound : (traceBits v a).length≤a.size+j := by rw [trace_size]; omega
      simpa only [traceBits,List.getElem?_cons_succ,List.getElem?_append_right bound,trace_size,
        Nat.add_sub_cancel_left,show i+(a.size+j+1)=i+1+a.size+j by omega] using t
    have lhead := l 0 (by cases a <;> simp [Expr.size]); have rhead := r 0 (by cases b <;> simp [Expr.size])
    rw [trace_head,Nat.add_zero,Option.some.injEq] at lhead rhead
    intro g hg; rcases List.mem_cons.1 hg with rfl|ht
    · simp only [Gate.holds,←lhead,←rhead]; exact head.symm
    · rcases List.mem_append.1 ht with hl|hr
      · exact ha _ flat.1 l lhead _ hl
      · exact hb _ flat.2 r rhead _ hr

end GardenQBF

/-! ## ToCNF -/

namespace GardenQBF
open DyadicGarden

def value (ls : List Bool) (i : Nat) := ls[i]?.getD false

def gateMatrix (m : Nat) (e : Expr) : CNF := [⟨m,true⟩]::(gateList m e).flatMap Gate.clauses

theorem matrix_gates (m : Nat) (e : Expr) (v : Nat→Bool) :
    Sat (gateMatrix m e) v ↔ v m=true ∧ ∀ g∈gateList m e,g.holds v := by
  constructor
  · intro h
    have one := h _ (.head _)
    refine ⟨by simpa using one,?_⟩
    intro g hg; apply (gate_cnf g _).1; intro c hc
    exact h c (.tail _ (List.mem_flatMap.2 ⟨g,hg,hc⟩))
  · rintro ⟨one,all⟩ c hc; rcases List.mem_cons.1 hc with rfl|ht
    · exact ⟨_,.head _,one⟩
    · obtain ⟨g,hg,mem⟩ := List.mem_flatMap.1 ht
      exact (gate_cnf g _).2 (all g hg) c mem

private theorem flat_eval {u v : Nat→Bool} (e : Expr) (closed : Flat m e) (h : ∀ j<m,u j=v j) :
    e.eval (fun _ i => u i)=e.eval (fun _ i => v i) := by
  induction e with
  | lit => rfl
  | atom r j => exact h j closed.2
  | neg _ ih => exact congrArg (!·) (ih closed)
  | conj _ _ a b | disj _ _ a b | xor _ _ a b => simp only [Expr.eval,a closed.1,b closed.2]

theorem tseitin_equiv (e : Expr) (xs : List Bool) (closed : Flat xs.length e) :
    e.eval (valuation xs)=true ↔
    ∃ tail : List Bool,tail.length=e.size ∧ Sat (gateMatrix xs.length e) (value (xs++tail)) := by
  have agree (bs : List Bool) (j : Nat) (hj : j<xs.length) :
      value (xs++bs) j=value xs j := by simp [value,List.getElem?_append_left hj]
  constructor
  · intro yes
    let tb := traceBits (value xs) e
    have head := trace_head (value xs) e
    have found (j : Nat) : value (xs++tb) (xs.length+j)=(tb[j]?).getD false := by
      simp [value,List.getElem?_append_right (show xs.length≤xs.length+j by omega),show xs.length+j-xs.length=j by omega]
    refine ⟨tb,trace_size ..,(matrix_gates ..).2 ⟨?_,?_⟩⟩
    · have h := found 0; simp only [Nat.add_zero] at h
      rw [h,show tb[0]?=some (e.eval (valuation xs)) from head,yes]; rfl
    · apply gate_complete e xs.length _ (value xs) closed (agree tb)
      intro j hj; rw [found]
      exact (List.getElem?_eq_getElem (l:=tb) (by simpa [tb,trace_size] using hj)).trans
        (by simp [List.getElem?_eq_getElem (l:=tb) (by simpa [tb,trace_size] using hj)])
  · rintro ⟨tb,_,sat⟩
    obtain ⟨one,eq⟩ := (matrix_gates ..).1 sat
    exact ((flat_eval e closed (agree tb)).symm.trans ((gate_sound _ _ _ eq).symm.trans one))

def single_append (xs ys : List Bool) (p : List Bool→Prop) :
    single (xs++ys) p ↔ single xs (fun as => single ys (fun bs => p (as++bs))) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,single,Bool.false_eq_true,if_false,if_true]
    · exact forall_congr' (fun b => ih (fun t => p (b::t)))
    · exact exists_congr (fun b => ih (fun t => p (b::t)))

structure SparseQ where
  flags : List Bool
  clauses : CNF

def SparseQ.True (s : SparseQ) := single s.flags (fun xs => Sat s.clauses (value xs))

def toSparse (q : Formula) : SparseQ :=
  let p := blockPrefix q.width true q.blocks
  let e := linear q.blocks q.width q.matrix
  ⟨p++List.replicate e.size true,gateMatrix p.length e⟩

theorem cnf_correct (q : Formula) : q.True ↔ (toSparse q).True := by
  rw [ordinary_qbf]
  let p := blockPrefix q.width true q.blocks
  let e := linear q.blocks q.width q.matrix
  change single p _ ↔ single (p++List.replicate e.size true) _
  rw [single_append]
  apply single_congr; intro xs len
  have flat : Flat xs.length e := by rw [len]; dsimp [p,e]; rw [prefix_length]; exact linear_flat .. 
  have spec := tseitin_equiv e xs flat
  rw [len] at spec
  apply spec.trans
  have q' := block_single e.size true [] (fun bs => Sat (gateMatrix p.length e) (value (xs++bs)))
  simpa [single] using q'.symm

theorem sparse_size (q : Formula) :
    (toSparse q).flags.length=q.blocks*q.width+q.matrix.size ∧
    (toSparse q).clauses.length=1+4*q.matrix.size ∧
    ∀ c∈(toSparse q).clauses,c.length≤3 := by
  have size (xs : List Gate) : (xs.flatMap Gate.clauses).length=4*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [Gate.clauses,ih,Nat.mul_add,Nat.mul_comm] at *; omega
  simp only [toSparse,List.length_append,List.length_replicate,prefix_length,linear_size,true_and,
    gateMatrix,List.length_cons,size,gate_count,Nat.add_comm (4*_)]
  intro c hc
  rcases List.mem_cons.1 hc with rfl|hm
  · simp
  · obtain ⟨g,_,h⟩ := List.mem_flatMap.1 hm
    simp only [Gate.clauses,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [Gate.clause]

theorem garden_iff_3cnf (s : Input) :
    Win (gridRules (grid s)) (position s) ↔ (toSparse (fromGarden s)).True :=
  (garden_iff_qbf s).trans (cnf_correct _)
end GardenQBF

/-! ## SparseInput -/

namespace GardenQBF
open Hackengarden GardenFormula NormalGarden

/-- An out-of-range variable has the fixed value false in the sparse syntax. -/
def automatic (n : Nat) (c : Clause) := c.any (fun l =>
  (decide (n≤l.idx) && !l.pos) || decide (Lit.mk l.idx (!l.pos)∈c))

def incidence (n : Nat) (c : Clause) (j : Nat) : Option Bool :=
  let i := n-1-j
  if Lit.mk i true∈c then some true else if Lit.mk i false∈c then some false else none

def liveRows (s : SparseQ) := s.clauses.filter (fun c => !automatic s.flags.length c)

def toFinite (s : SparseQ) : QCNF :=
  let n := s.flags.length
  ⟨s.flags.reverse.map (!·),(liveRows s).map fun c => (List.range n).map (incidence n c)⟩

private theorem automatic_yes (c : Clause) (h : automatic xs.length c=true) :
    ∃ l∈c,value xs l.idx=l.pos := by
  simp only [automatic,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨l,hl,out|opp⟩ := h
  · refine ⟨l,hl,?_⟩; rw [value,List.getElem?_eq_none out.1,out.2]; rfl
  · by_cases eq : value xs l.idx=l.pos
    · exact ⟨l,hl,eq⟩
    · exact ⟨_,opp,by cases a : l.pos <;> cases b : value xs l.idx <;> simp_all⟩

private theorem incidence_spec (c : Clause) (clean : automatic n c=false) (j : Nat) (q : Bool) :
    incidence n c j=some q ↔ Lit.mk (n-1-j) q∈c := by
  have dis : ∀ i, Lit.mk i true∈c → Lit.mk i false∉c := by
    intro i pos neg
    have on : automatic n c=true := List.any_eq_true.2 ⟨_,pos,by simp [neg]⟩
    rw [clean] at on; contradiction
  cases q <;> by_cases yes : Lit.mk (n-1-j) true∈c <;>
    by_cases no : Lit.mk (n-1-j) false∈c <;> simp_all [incidence]

private theorem row_matrix {v : Nat→Bool} (c : Clause) (clean : automatic xs.length c=false)
    (matchV : ∀ j<xs.length,v j=value xs (xs.length-1-j)) :
    (∃ j,j<xs.length ∧ incidence xs.length c j=some (v j)) ↔ ∃ l∈c,value xs l.idx=l.pos := by
  constructor
  · rintro ⟨j,hj,eq⟩
    exact ⟨_,(incidence_spec c clean j _).1 eq,(matchV j hj).symm⟩
  · rintro ⟨l,hl,eq⟩
    have lt : l.idx<xs.length := by
      apply Classical.byContradiction; intro no
      have ge := Nat.le_of_not_gt no
      have off : l.pos=false := by simpa [value,List.getElem?_eq_none ge] using eq.symm
      have on : automatic xs.length c=true := List.any_eq_true.2 ⟨l,hl,by simp [ge,off]⟩
      rw [clean] at on; contradiction
    let j := xs.length-1-l.idx
    have hj : j<xs.length := by dsimp [j]; omega
    have flip : xs.length-1-j=l.idx := by dsimp [j]; omega
    refine ⟨j,hj,(incidence_spec c clean j _).2 ?_⟩
    rw [matchV j hj,flip,eq]; exact hl

private theorem list_matrix (s : SparseQ) (xs : List Bool) (len : xs.length=s.flags.length)
    (matchV : ∀ j<xs.length,v j=value xs (xs.length-1-j)) :
    matrix (toFinite s).toInstance v ↔ Sat s.clauses (value xs) := by
  let rows := liveRows s
  have variables : (toFinite s).toInstance.n=xs.length := by simp [toFinite,QCNF.toInstance,len]
  have clauses : (toFinite s).toInstance.c=rows.length := by simp [toFinite,QCNF.toInstance,rows]
  have cell (c j : Nat) (hc : c<rows.length) (hj : j<xs.length) :
      (toFinite s).toInstance.literal c j=incidence xs.length rows[c] j := by
    have hj' : j<(List.range s.flags.length).length := by simpa [←len] using hj
    have got := List.getElem?_eq_getElem (l:=liveRows s) hc
    simp [toFinite,QCNF.toInstance,List.getElem?_eq_getElem hj',got,rows,len]
  have good (c : Nat) (hc : c<rows.length) : automatic xs.length rows[c]=false := by
    have mem : rows[c]∈liveRows s := List.getElem_mem hc
    simpa only [len,Bool.not_eq_true'] using (List.mem_filter.1 mem).2
  constructor
  · intro h c hc
    cases au : automatic xs.length c with
    | true => exact automatic_yes c au
    | false =>
      have mem : c∈rows := List.mem_filter.2 ⟨hc,by simpa [←len] using au⟩
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.1 mem
      obtain ⟨j,hj,eq⟩ := h i (by rwa [clauses])
      rw [variables] at hj; rw [cell i j hi hj,e] at eq
      exact (row_matrix c au matchV).1 ⟨j,hj,eq⟩
  · intro h i hi
    rw [clauses] at hi
    have mem : rows[i]∈liveRows s := List.getElem_mem hi
    obtain ⟨j,hj,eq⟩ := (row_matrix rows[i] (good i hi) matchV).2 (h _ (List.mem_filter.1 mem).1)
    exact ⟨j,variables ▸ hj,(cell i j hi hj).trans eq⟩


theorem sparse_finite (s : SparseQ) : s.True ↔ TrueQBF (toFinite s).toInstance := by
  let I := (toFinite s).toInstance
  let N := s.flags.length
  have n : I.n=N := by simp [I,N,toFinite,QCNF.toInstance]
  have walk (es : List Bool) (pr xs : List Bool) (split : s.flags=pr++es)
      (len : xs.length=pr.length) (v : Nat→Bool)
      (agree : ∀ j,es.length≤j → j<N → v j=value xs (N-1-j)) :
      eval I es.length v ↔ single es (fun tail => Sat s.clauses (value (xs++tail))) := by
    induction es generalizing pr xs v with
    | nil =>
      have eq : xs.length=N := by simp [N,split,len]
      simpa [eval,single] using (list_matrix s xs eq (fun j hj => by rw [eq] at hj ⊢; exact agree j (Nat.zero_le _) hj))
    | cons b es ih =>
      have Nlen : N=pr.length+es.length+1 := by dsimp [N]; rw [split]; simp [Nat.add_assoc]
      have typ : I.univ es.length= !b := by
        change ((s.flags.reverse.map (!·))[es.length]?).getD false=_
        rw [split,List.reverse_append,List.reverse_cons,List.getElem?_map,List.append_assoc]
        rw [List.getElem?_append_right (show es.reverse.length≤es.length by simp),List.length_reverse,Nat.sub_self]
        rfl
      have branch (z : Bool) : eval I es.length (put v es.length z) ↔
          single es (fun t => Sat s.clauses (value (xs++(z::t)))) := by
        have rec := ih (pr++[b]) (xs++[z]) (by simpa [List.append_assoc] using split)
          (by simp [len]) (put v es.length z) (by
            intro j lower upper
            by_cases eq : j=es.length
            · subst j
              have idx : N-1-es.length=xs.length := by omega
              simp [put,idx,value,List.getElem?_append_right (Nat.le_refl xs.length)]
            · have idx : N-1-j<xs.length := by omega
              rw [put,if_neg eq,agree j (by simp only [List.length_cons]; omega) upper]
              simp [value,List.getElem?_append_left idx])
        simpa [List.append_assoc] using rec
      simp only [List.length_cons,eval,typ,single]
      cases b with
      | false => exact forall_congr' branch
      | true => exact exists_congr branch
  have hh := walk s.flags [] [] (by simp) rfl (fun _ => false) (fun j a b => by dsimp [N] at b; omega)
  simpa [SparseQ.True,TrueQBF,n,I] using hh.symm

def sparseGarden (q : SparseQ) := encode (toFinite q)

theorem sparse_to_garden (q : SparseQ) : q.True ↔ Win (sparseGarden q) :=
  (sparse_finite q).trans (encode_correct _)

theorem finite_to_three (s : DyadicGarden.Input) :
    DyadicGarden.Win (DyadicGarden.gridRules (DyadicGarden.grid s)) (DyadicGarden.position s) ↔
      TrueQBF (toFinite (toSparse (fromGarden s))).toInstance :=
  (garden_iff_3cnf s).trans (sparse_finite _)

end GardenQBF

/-! ## UniformMatrix -/

namespace GardenQBF
open GardenSearch DyadicGarden

/-- A syntax generator and its word-operation charge. The leaf and constructor
    charges include control dispatch, input-word inspection or comparison,
    index arithmetic, and output-node construction. The long loops below
    use one of these constructors at every iteration. -/
structure Printed where
  term : Expr
  ticks : Nat
  bound : ticks≤32*term.size

def outBit (b : Bool) : Printed := ⟨.lit b,16,by change 16≤32*1; decide⟩
def outVar (r j : Nat) : Printed := ⟨.atom r j,16,by change 16≤32*1; decide⟩
def outNot (a : Printed) : Printed :=
  ⟨.neg a.term,a.ticks+8,by have h := a.bound; change _≤32*(a.term.size+1); omega⟩

inductive Connective | and_ | or_ | xor_

def Connective.apply : Connective→Expr→Expr→Expr
  | .and_ => .conj | .or_ => .disj | .xor_ => .xor

def outPair (op : Connective) (a b : Printed) : Printed :=
  ⟨op.apply a.term b.term,a.ticks+b.ticks+16,by
    have l := a.bound; have r := b.bound
    cases op <;> simp only [Connective.apply,Expr.size] <;> omega⟩

def emitSome (f : α→Printed) : List α→Printed
  | [] => outBit false
  | a::as => outPair .or_ (f a) (emitSome f as)

def emitEvery (f : α→Printed) : List α→Printed
  | [] => outBit true
  | a::as => outPair .and_ (f a) (emitEvery f as)

private theorem emit_some (f : α→Printed) (ls : List α) :
    (emitSome f ls).term=anyE (ls.map fun a => (f a).term) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => change Expr.disj _ _=Expr.disj _ _; rw [ih]; rfl

private theorem emit_every (f : α→Printed) (ls : List α) :
    (emitEvery f ls).term=allE (ls.map fun a => (f a).term) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => change Expr.conj _ _=Expr.conj _ _; rw [ih]; rfl

def emitKey (d r p : Nat) := emitEvery (fun i =>
  if p.testBit i then outVar r (d+i) else outNot (outVar r (d+i))) (List.range d)

private theorem emit_key (d r p : Nat) : (emitKey d r p).term=keyE d r p := by
  rw [emitKey,emit_every]
  unfold keyE bits; congr 1; apply List.map_congr_left
  intro j _; split <;> rfl

def emitLE (r x : Nat) : Nat→Printed
  | 0 => outBit true
  | d+1 => outPair (if x.testBit d then .or_ else .and_)
      (outNot (outVar r d)) (emitLE r x d)

private theorem emit_le (d r x : Nat) : (emitLE r x d).term=leWord (.atom r) x d := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [emitLE,leWord]; split <;> simp [outPair,Connective.apply,outNot,outVar,ih]

def emitFace (dec : Nat→Flower) (ps bs : List Nat) (f g : Nat→Printed) :=
  emitSome (fun p => outPair .and_ (f p)
    (emitEvery (fun b => if Weaker (dec p) (dec b) then outBit true else outNot (g b)) bs)) ps

private theorem emit_face (dec : Nat→Flower) (ps bs : List Nat) (f g : Nat→Printed) :
    (emitFace dec ps bs f g).term=faceE dec ps bs (fun p => (f p).term) (fun p => (g p).term) := by
  rw [emitFace,emit_some]; unfold faceE; congr 1
  apply List.map_congr_left; intro p _
  simp only [outPair,Connective.apply,emit_every,Expr.conj.injEq,true_and]
  congr 1; apply List.map_congr_left; intro b _; split <;> rfl

def emitLegal (dec : Nat→Flower) (d r : Nat) (ps : List Nat) (f : Nat→Printed) :=
  emitSome (fun p => outPair .and_ (f p)
    (outPair .and_ (emitKey d r p) (emitLE r (dec p).mask d))) ps

private theorem emit_legal (dec : Nat→Flower) (d r : Nat) (ps : List Nat) (f : Nat→Printed) :
    (emitLegal dec d r ps f).term=legalE dec d r ps (fun p => (f p).term) := by
  simp [emitLegal,legalE,emit_some,outPair,Connective.apply,emit_key,emit_le]

def emitTree (dec : Nat→Flower) (d : Nat) : Nat → Nat → Nat → Nat → List Nat → List Nat →
    (Nat→Printed) → (Nat→Printed) → (Nat→Printed) → Printed
  | 0,_,_,_,_,_,_,_,x => emitSome x (List.range d)
  | k+1,r,n,m,ps,bs,f,g,x =>
    if n<m then outBit true else if m+1<n then outBit false else if n=0 then emitSome x (List.range d) else
      let rest := emitTree dec d k (r+1) m (n-1) bs ps g (fun p => outPair .and_ (f p) (outNot (emitKey d r p)))
        (fun j => outPair .xor_ (outVar r j) (x j))
      let step := outPair .and_ (emitLegal dec d r ps f) (outNot rest)
      if n=m then outPair .or_ (emitFace dec ps bs f g) step else step

theorem emit_tree (dec : Nat→Flower) (d k r n m : Nat) (ps bs : List Nat) (f g x : Nat→Printed) :
    (emitTree dec d k r n m ps bs f g x).term=
    build dec d k r n m ps bs (fun p => (f p).term) (fun p => (g p).term) (fun j => (x j).term) := by
  induction k generalizing r n m ps bs f g x with
  | zero => exact emit_some x _
  | succ k ih =>
    simp only [emitTree,build]
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> first | exact emit_some x _ | skip
    split <;> simp only [outPair,Connective.apply,outNot,emit_face,emit_legal,ih,emit_key,outVar,removeE,updateScore] <;> rfl

def uniformTree (s : Input) : Printed :=
  let root := taggedRoot s
  emitTree (taggedDecode (magWidth s) (inputBits s)) (4*inputBits s) root.size 0
    root.hand.length root.other.length root.hand root.other
    (fun _ => outBit true) (fun _ => outBit true) (fun j => outBit (root.score.testBit j))

/-- The matrix can be generated by a uniform program whose charged syntax and
    fixed-width word operations are bounded by a degree-five polynomial. -/
theorem uniform_reverse (s : Input) :
    let n := inputBits s
    let d := 4*n
    let M := 1+n*allowance d
    (uniformTree s).term=(fromGarden s).matrix ∧
      (uniformTree s).ticks≤32*((n+1)*matrixStage n d M) := by
  have eq : (uniformTree s).term=(fromGarden s).matrix := emit_tree .. 
  have b := (uniformTree s).bound
  rw [eq] at b
  exact ⟨eq,Nat.le_trans b (Nat.mul_le_mul_left _ (reverse_size s).2.2)⟩

end GardenQBF

/-! ## CNFTime -/

namespace GardenQBF
open Hackengarden

/-- Count sequential list copying, including the end marker. -/
def copyAppend (xs ys : List α) : Work (List α) :=
  match xs with
  | [] => ⟨ys,1⟩
  | x::xt => let r := copyAppend xt ys; ⟨x::r.value,r.ticks+2⟩

theorem copied (xs ys : List α) :
    (copyAppend xs ys).value=xs++ys ∧ (copyAppend xs ys).ticks=1+2*xs.length := by
  induction xs with
  | nil => simp [copyAppend]
  | cons a xs ih => simp [copyAppend,ih.1,ih.2]; omega

structure GateOutput where
  gates : List Gate
  count : Nat
  ticks : Nat

def binaryGates (op : Bool→Bool→Bool) (i : Nat) (a : GateOutput) (b : GateOutput) : GateOutput :=
  let atB := i+1+a.count
  let appended := copyAppend a.gates b.gates
  ⟨⟨i,i+1,atB,op⟩::appended.value,a.count+b.count+1,a.ticks+b.ticks+appended.ticks+14⟩

def writeGates (i : Nat) : Expr→GateOutput
  | .lit b => ⟨[⟨i,i,i,fun _ _ => b⟩],1,8⟩
  | .atom _ j => ⟨[⟨i,j,j,fun x _ => x⟩],1,8⟩
  | .neg a => let s := writeGates (i+1) a; ⟨⟨i,i+1,i+1,fun x _ => !x⟩::s.gates,s.count+1,s.ticks+8⟩
  | .conj a b => let s := writeGates (i+1) a; binaryGates (· && ·) i s (writeGates (i+1+s.count) b)
  | .disj a b => let s := writeGates (i+1) a; binaryGates (· || ·) i s (writeGates (i+1+s.count) b)
  | .xor a b => let s := writeGates (i+1) a; binaryGates Bool.xor i s (writeGates (i+1+s.count) b)

theorem write_gates (e : Expr) (i cap : Nat) (h : e.size≤cap) :
    (writeGates i e).gates=gateList i e ∧ (writeGates i e).count=e.size ∧
      (writeGates i e).ticks≤e.size*(2*cap+16) := by
  induction e generalizing i with
  | lit | atom => simp [writeGates,gateList,Expr.size]
  | neg a ih =>
    have t := ih (i+1) (by dsimp [Expr.size] at h; omega)
    simp only [writeGates,gateList,Expr.size,t.1,t.2.1,true_and]
    rw [Nat.succ_mul]; omega
  | conj a b ha hb | disj a b ha hb | xor a b ha hb =>
    have l := ha (i+1) (by dsimp [Expr.size] at h; omega)
    have r := hb (i+1+a.size) (by dsimp [Expr.size] at h; omega)
    have cp := copied (gateList (i+1) a) (gateList (i+1+a.size) b)
    simp only [writeGates,binaryGates,l.1,l.2.1,r.1,r.2.1,gateList,cp.1,cp.2,gate_count,Expr.size,
      true_and,Nat.add_mul,Nat.one_mul] at *
    omega

def writeClauses : List Gate→Work CNF
  | [] => ⟨[],1⟩
  | g::gs =>
    let r := writeClauses gs
    ⟨g.clause false false::g.clause false true::g.clause true false::g.clause true true::r.value,r.ticks+32⟩

theorem write_clauses (gs : List Gate) :
    (writeClauses gs).value=gs.flatMap Gate.clauses ∧ (writeClauses gs).ticks=1+32*gs.length := by
  induction gs with
  | nil => simp [writeClauses]
  | cons g gs ih => simp only [writeClauses,List.flatMap_cons,Gate.clauses,List.cons_append,List.nil_append,ih.1,ih.2,
      List.length_cons,Nat.mul_succ,true_and]; omega

def writeThree (i : Nat) (e : Expr) : Work CNF :=
  let g := writeGates i e
  let rows := writeClauses g.gates
  ⟨[⟨i,true⟩]::rows.value,g.ticks+rows.ticks+3⟩

theorem write_three (i : Nat) (e : Expr) :
    (writeThree i e).value=gateMatrix i e ∧ (writeThree i e).ticks≤4+e.size*(2*e.size+48) := by
  have g := write_gates e i e.size (Nat.le_refl _)
  have r := write_clauses (writeGates i e).gates
  simp only [writeThree,gateMatrix,r.1,g.1,r.2,gate_count,true_and,Nat.mul_add] at *
  rw [r.1,r.2]; exact ⟨rfl,by omega⟩

end GardenQBF

/-! ## GeometryTime -/

namespace Hackengarden
open GardenFormula

/-- Traversal charge includes the index test, one list-node allocation, and
    advancing the cursor. The callback accounts for its local work. -/
def visitMap (f : α→Work β) : List α→Work (List β)
  | [] => ⟨[],1⟩
  | a::as => let v := f a; let r := visitMap f as; ⟨v.value::r.value,v.ticks+r.ticks+3⟩

theorem visit_map (xs : List α) (f : α→Work β) (h : ∀ a∈xs,(f a).ticks≤c) :
    (visitMap f xs).value=xs.map (fun a => (f a).value) ∧
    (visitMap f xs).ticks≤1+xs.length*(c+3) := by
  induction xs with
  | nil => simp [visitMap]
  | cons a xs ih =>
    have t := ih (fun b hb => h b (.tail _ hb))
    have b := h a (.head _)
    simp only [visitMap,List.map_cons,List.length_cons,t.1,true_and]
    rw [Nat.succ_mul]; omega

def writeSlot (n c : Nat) (atk : Bool) (a : Act) : Work Slot :=
  let w := field (shape n c)+1
  let r := visitMap (fun j => (⟨digitWire n c atk a j,64⟩ : Work Wire)) (List.range w)
  ⟨⟨enabled a,r.value⟩,r.ticks+2*w+8⟩

def writeSlots (n c : Nat) (atk : Bool) : Work (List Slot) :=
  let w := field (shape n c)+1
  let head := visitMap (fun j => (⟨Wire.constant (atk && decide (j=3*n+1)),8⟩ : Work Wire)) (List.range w)
  let tail := visitMap (writeSlot n c atk) (candidates n c)
  ⟨⟨Wire.constant true,head.value⟩::tail.value,head.ticks+tail.ticks+2*w+20*(n+c+1)⟩

theorem made_slots (n c : Nat) (atk : Bool) :
    (writeSlots n c atk).value=buildSlots n c atk ∧
    (writeSlots n c atk).ticks≤(3*n+c+1)*(70*(field (shape n c)+1)+12)+20*(n+c+1) := by
  let w := field (shape n c)+1
  have on (a : Act) := visit_map (List.range w) (fun j => (⟨digitWire n c atk a j,64⟩ : Work Wire))
    (c:=64) (fun _ _ => Nat.le_refl _)
  have hs (a : Act) : (writeSlot n c atk a).ticks≤69*w+9 := by
    have b := (on a).2; rw [List.length_range] at b
    change (visitMap (fun j => (⟨digitWire n c atk a j,64⟩ : Work Wire)) (List.range w)).ticks+2*w+8 ≤_; omega
  have tail := visit_map (candidates n c) (writeSlot n c atk) (fun a _ => hs a)
  have hd := visit_map (List.range w) (fun j => (⟨Wire.constant (atk && decide (j=3*n+1)),8⟩ : Work Wire))
    (c:=8) (fun _ _ => Nat.le_refl _)
  constructor
  · change _::_= _::_
    rw [List.cons.injEq]; refine ⟨?_,?_⟩
    · exact congrArg (Slot.mk (Wire.constant true)) hd.1
    · rw [tail.1]; apply List.map_congr_left
      intro a _; exact congrArg (Slot.mk (enabled a)) (on a).1
  · have l := hd.2; have t := tail.2
    rw [List.length_range] at l; rw [candidates_len] at t
    change (visitMap (fun j => (⟨Wire.constant (atk && decide (j=3*n+1)),8⟩ : Work Wire)) (List.range w)).ticks+
      (visitMap (writeSlot n c atk) (candidates n c)).ticks+2*w+20*(n+c+1)≤(3*n+c+1)*(70*w+12)+20*(n+c+1)
    rw [Nat.succ_mul (3*n+c) (70*w+12)]
    have more := Nat.mul_le_mul_left (3*n+c) (show 69*w+9+3≤70*w+12 by omega)
    omega

/-- The physical encoder uniform in both dimensions and the input table.
    The printed object consists of binary words, in little-endian order. -/
def uniformHand (f : QCNF) (side : Bool) : Work (List (List Bool)) :=
  let n := f.quantifiers.length
  let c := f.rows.length
  let s := writeSlots n c side
  let w := runBits f s.value
  ⟨w.value,s.ticks+w.ticks+n+c+3⟩

theorem uniform_hand (f : QCNF) (side : Bool) :
    let n := f.quantifiers.length
    let c := f.rows.length
    let u := uniformHand f side
    u.value.map readNat=(if side then red f.toInstance else blue f.toInstance).map Nat.succ ∧
    u.ticks ≤ (3*n+c+1)*(70*(5*n+2*c+7)+12)+20*(n+c+1)+
      (1+((3*n+c+1)*(5*n+2*c+8))*(formulaSize f+10))+n+c+3 := by
  have slots := made_slots f.quantifiers.length f.rows.length side
  have h := sequential_encoder f side
  have fld : field (shape f.quantifiers.length f.rows.length)+1=5*f.quantifiers.length+2*f.rows.length+7 := by
    simp [field,shape,width]; omega
  dsimp only [uniformHand]; rw [slots.1]
  refine ⟨h.1,?_⟩
  rw [fld] at slots
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add slots.2 h.2) _) _) _

end Hackengarden

/-! ## PrepareTime -/

namespace GardenQBF
open GardenSearch DyadicGarden Hackengarden NormalGarden

def eraseFlower (f : Flower) : List Flower → Work (Option (List Flower))
  | [] => ⟨none,1⟩
  | a::as => if a=f then ⟨some as,5⟩ else
    let r := eraseFlower f as; ⟨r.value.map (a::·),r.ticks+9⟩

private theorem erased_flower (x : Flower) (ys : List Flower) :
    (eraseFlower x ys).value=(if x∈ys then some (ys.erase x) else none) ∧
    (eraseFlower x ys).ticks≤1+9*ys.length := by
  induction ys with
  | nil => simp [eraseFlower]
  | cons a ys ih =>
    by_cases eq : a=x
    · subst a; simp [eraseFlower]; omega
    · by_cases h : x∈ys <;> simp [eraseFlower,eq,Ne.symm eq,h,ih.1] <;> omega

def cancelT : List Flower → List Flower → Work (List Flower × List Flower)
  | [],bs => ⟨([],bs),1⟩
  | p::ps,bs =>
    let e := eraseFlower p bs
    match e.value with
    | some t => let r := cancelT ps t; ⟨r.value,e.ticks+r.ticks+4⟩
    | none => let r := cancelT ps bs; ⟨(p::r.value.1,r.value.2),e.ticks+r.ticks+4⟩

theorem cancel_time (ps bs : List Flower) (cap : Nat) (n : bs.length≤cap) :
    (cancelT ps bs).value=cancel ps bs ∧ (cancelT ps bs).ticks≤1+ps.length*(9*cap+5) := by
  induction ps generalizing bs with
  | nil => simp [cancelT,cancel]
  | cons p ps ih =>
    have z := erased_flower p bs
    by_cases eq : p∈bs
    · have len := (GardenFormula.pick_erase eq).length
      have h := ih (bs.erase p) (by omega)
      simp only [cancelT,z.1,eq,if_true,cancel,h.1,true_and,List.length_cons]
      rw [Nat.succ_mul]; omega
    · have h := ih bs n
      simp only [cancelT,z.1,eq,if_false,cancel,h.1,true_and,List.length_cons]
      rw [Nat.succ_mul]; omega

def flowerCharge (f : EncodedFlower) := 2*(bitlen f.mask+bitlen f.numerator+(f.exponent+1))+3

def scanFlowers : List EncodedFlower → Work (Nat × Nat)
  | [] => ⟨(0,0),1⟩
  | p::ps => let r := scanFlowers ps
             ⟨(flowerCharge p+r.value.1,max p.exponent r.value.2),r.ticks+flowerCharge p+12⟩

private theorem scanned (ps : List EncodedFlower) :
    (scanFlowers ps).value=((ps.map flowerCharge).sum,(ps.map EncodedFlower.exponent).foldr max 0) ∧
    (scanFlowers ps).ticks=1+(ps.map flowerCharge).sum+12*ps.length := by
  induction ps with
  | nil => simp [scanFlowers]
  | cons p ps ih => simp [scanFlowers,ih.1,ih.2]; omega

def heapCharge (v : Nat) := 2*bitlen v+2
def scanHeaps : List Nat→Work (Nat × Nat)
  | [] => ⟨(0,0),1⟩
  | h::hs => let r := scanHeaps hs; ⟨(heapCharge h+r.value.1,h ^^^ r.value.2),r.ticks+heapCharge h+8⟩

private theorem scanned_heaps (hs : List Nat) :
    (scanHeaps hs).value=((hs.map heapCharge).sum,nim hs) ∧ (scanHeaps hs).ticks=1+(hs.map heapCharge).sum+8*hs.length := by
  induction hs with
  | nil => simp [scanHeaps,nim]
  | cons p ps ih => simp [scanHeaps,nim,ih.1,ih.2]; omega

def numberWords (n k : Nat) : List Flower → Nat → Work (List Nat)
  | [],_ => ⟨[],1⟩
  | p::ps,i => let r := numberWords n k ps (i+1); ⟨XorBounds.block n (pack k p) i ::r.value,r.ticks+14⟩

private theorem numbered (n k : Nat) (ps : List Flower) (i : Nat) :
    (numberWords n k ps i).value=tagCards n (ps.map (pack k)) i ∧
      (numberWords n k ps i).ticks=1+14*ps.length := by
  induction ps generalizing i with
  | nil => simp [numberWords,tagCards]
  | cons p ps ih => simp [numberWords,tagCards,(ih (i+1)).1,(ih (i+1)).2]; omega

structure Prepared where
  bits : Nat
  root : Node
  ticks : Nat

def prepare (s : Input) : Prepared :=
  let joined := copyAppend s.op s.ow
  let data := scanFlowers joined.value
  let hs := scanHeaps s.heaps
  let n := 3+data.value.1+hs.value.1
  let lift (f : EncodedFlower) : Work Flower := ⟨liftFlower data.value.2 f,12⟩
  let p := visitMap lift s.op
  let b := visitMap lift s.ow
  let reduced := cancelT p.value b.value
  let a1 := numberWords n (2*n) reduced.value.1 0
  let b1 := numberWords n (2*n) reduced.value.2 0
  ⟨n,⟨a1.value,b1.value,hs.value.2⟩,joined.ticks+data.ticks+hs.ticks+p.ticks+b.ticks+
    reduced.ticks+a1.ticks+b1.ticks+20⟩

theorem prepared_root (s : Input) :
    (prepare s).bits=inputBits s ∧ (prepare s).root=taggedRoot s ∧
      (prepare s).ticks≤40+60*inputBits s+(inputBits s)*(9*inputBits s+5) := by
  have j := copied s.op s.ow
  have scan := scanned (s.op++s.ow)
  have heap := scanned_heaps s.heaps
  let lift (f : EncodedFlower) : Work Flower := ⟨liftFlower (grid s) f,12⟩
  have pl := visit_map s.op lift (c:=12) (fun _ _ => Nat.le_refl _)
  have bl := visit_map s.ow lift (c:=12) (fun _ _ => Nat.le_refl _)
  have counts := input_cardinalities s
  let ps := s.op.map (liftFlower (grid s))
  let bs := s.ow.map (liftFlower (grid s))
  have pL : ps.length=s.op.length := List.length_map _
  have bL : bs.length=s.ow.length := List.length_map _
  have c := cancel_time ps bs (inputBits s) (by omega)
  let z := cancel ps bs
  obtain ⟨_,xs,pa,pb⟩ := cancel_spec ps bs
  have left := pa.length_eq; have right := pb.length_eq
  change ps.length=(z.1++xs).length at left
  change bs.length=(z.2++xs).length at right
  simp only [List.length_append] at left right
  have na := numbered (inputBits s) (2*inputBits s) z.1 0
  have nb := numbered (inputBits s) (2*inputBits s) z.2 0
  have arg : 3+(List.map flowerCharge (s.op++s.ow)).sum+(List.map heapCharge s.heaps).sum=inputBits s := rfl
  have dd : (List.map EncodedFlower.exponent (s.op++s.ow)).foldr max 0=grid s := rfl
  change (visitMap lift s.op).value=ps ∧ _ at pl
  change (visitMap lift s.ow).value=bs ∧ _ at bl
  change (cancelT ps bs).value=z ∧ _ at c
  simp only [prepare,j.1,j.2,scan.1,scan.2,heap.1,heap.2,dd,arg,List.length_append]
  rw [show (fun f : EncodedFlower => (⟨liftFlower (grid s) f,12⟩ : Work Flower))=lift from rfl]
  simp only [pl.1,bl.1,c.1,na.1,nb.1,na.2,nb.2,true_and]
  refine ⟨rfl,?_⟩
  have ml := Nat.mul_le_mul_right (9*inputBits s+5) (show ps.length≤inputBits s by omega)
  omega

end GardenQBF

/-! ## TwoWay -/

namespace GardenQBF
open DyadicGarden GardenSearch Hackengarden NormalGarden

def flatT (n w : Nat) : Expr→Work Expr
  | .lit b => ⟨.lit b,2⟩
  | .atom r j => ⟨if r<n ∧ j<w then .atom 0 (r*w+j) else .lit false,8⟩
  | .neg a => let t := flatT n w a; ⟨.neg t.value,t.ticks+2⟩
  | .conj a b => let l := flatT n w a; let r := flatT n w b; ⟨.conj l.value r.value,l.ticks+r.ticks+3⟩
  | .disj a b => let l := flatT n w a; let r := flatT n w b; ⟨.disj l.value r.value,l.ticks+r.ticks+3⟩
  | .xor a b => let l := flatT n w a; let r := flatT n w b; ⟨.xor l.value r.value,l.ticks+r.ticks+3⟩

theorem flattened (n w : Nat) (e : Expr) : (flatT n w e).value=linear n w e ∧ (flatT n w e).ticks≤8*e.size := by
  induction e with
  | lit | atom => simp [flatT,linear,Expr.size]
  | neg _ ih => simp [flatT,linear,Expr.size,ih.1]; omega
  | conj _ _ ih jh | disj _ _ ih jh | xor _ _ ih jh => simp [flatT,linear,Expr.size,ih.1,jh.1]; omega

def prefixT (w : Nat) (e : Bool) : Nat→Work (List Bool)
  | 0 => ⟨[],1⟩
  | k+1 => let r := prefixT w (!e) k
           let a := copyAppend (List.replicate w e) r.value
           ⟨a.value,r.ticks+a.ticks+w+3⟩

theorem prefix_time (w k : Nat) (e : Bool) :
    (prefixT w e k).value=blockPrefix w e k ∧ (prefixT w e k).ticks=1+k*(3*w+4) := by
  induction k generalizing e with
  | zero => simp [prefixT,blockPrefix]
  | succ k ih =>
    have t := ih (!e); have cp := copied (List.replicate w e) (prefixT w (!e) k).value
    rw [t.1] at cp
    simp only [prefixT,blockPrefix,cp.1,cp.2,t.1,t.2,true_and,List.length_replicate]
    rw [Nat.succ_mul k]; omega

def post (q : Formula) : Work SparseQ :=
  let flat := flatT q.blocks q.width q.matrix
  let flags := prefixT q.width true q.blocks
  let gates := writeThree (q.blocks*q.width) flat.value
  let S := flat.value.size
  let pref := copyAppend flags.value (List.replicate S true)
  ⟨⟨pref.value,gates.value⟩,flat.ticks+flags.ticks+gates.ticks+pref.ticks+5*S+12⟩

def postBound (k w S : Nat) := 20+k*(3*w+4)+2*(k*w)+S*(2*S+61)

theorem post_time (q : Formula) : (post q).value=toSparse q ∧
    (post q).ticks≤postBound q.blocks q.width q.matrix.size := by
  have qf := flattened q.blocks q.width q.matrix
  have p := prefix_time q.width q.blocks true
  let e := linear q.blocks q.width q.matrix
  have en : e.size=q.matrix.size := linear_size .. 
  have gate := write_three (q.blocks*q.width) e
  have cp := copied (blockPrefix q.width true q.blocks) (List.replicate e.size true)
  simp only [en] at gate cp
  simp only [post,qf.1,p.1,p.2,toSparse,prefix_length,linear_size]
  change (SparseQ.mk (copyAppend _ _).value (writeThree _ e).value)=_ ∧ _
  rw [cp.1,gate.1]; refine ⟨rfl,?_⟩
  rw [cp.2,prefix_length]
  have bound := gate.2
  change (writeThree (q.blocks*q.width) (linear q.blocks q.width q.matrix)).ticks≤4+q.matrix.size*(2*q.matrix.size+48) at bound
  simp only [postBound,Nat.mul_add] at bound ⊢
  omega

def phase (N : Nat) (root : Node) : Work Formula :=
  let d := 4*N
  let e := emitTree (taggedDecode (2*N) N) d root.size 0 root.hand.length root.other.length root.hand root.other
    (fun _ => outBit true) (fun _ => outBit true) (fun j => outBit (root.score.testBit j))
  ⟨⟨2*d,root.size,e.term⟩,e.ticks+8*root.size+16⟩

def reverseProgram (s : Input) : Work SparseQ :=
  let p := prepare s
  let q := phase p.bits p.root
  let out := post q.value
  ⟨out.value,p.ticks+q.ticks+out.ticks+4⟩

def matrixCap (n : Nat) := (n+1)*matrixStage n (4*n) (1+n*allowance (4*n))
def reverseBound (n : Nat) := (40+60*n+n*(9*n+5))+(32*matrixCap n+8*n+16)+postBound n (8*n) (matrixCap n)+4

private theorem post_mono {k w s1 k' w' s2 : Nat} (a : k≤k') (b : w≤w') (c : s1≤s2) :
    postBound k w s1≤postBound k' w' s2 := by
  have z := Nat.mul_le_mul a (show 3*w+4≤3*w'+4 by omega)
  have z' := Nat.mul_le_mul a b
  have y := Nat.mul_le_mul c (show 2*s1+61≤2*s2+61 by omega)
  dsimp [postBound]; omega

/-- Uniform many-one reduction from the binary garden input to quantified
    3-CNF. The bound covers preparation, numbering, Boolean formula generation
    and renumbering, individual quantifiers, and writing the Tseitin clauses. -/
theorem reverse_program (s : Input) :
    (reverseProgram s).value=toSparse (fromGarden s) ∧ (reverseProgram s).ticks≤reverseBound (inputBits s) ∧
    (Win (gridRules (grid s)) (position s) ↔ (reverseProgram s).value.True) := by
  have p := prepared_root s
  have mat := uniform_reverse s
  have b := reverse_size s
  let n := inputBits s
  have phaseE : (phase n (taggedRoot s)).value=fromGarden s := congrArg
    (Formula.mk (2*(4*n)) (taggedRoot s).size) mat.1
  have cost : (phase n (taggedRoot s)).ticks≤32*matrixCap n+8*n+16 := by
    have l := (tagged_bounds s).2.2.1
    change (uniformTree s).ticks+8*(taggedRoot s).size+16≤_
    have h : (uniformTree s).ticks≤32*matrixCap n := mat.2
    dsimp only [n] at *; omega
  have post' := post_time (fromGarden s)
  have upper := post_mono b.1 (Nat.le_of_eq b.2.1) b.2.2
  change postBound _ _ _≤postBound n (8*n) (matrixCap n) at upper
  dsimp only [n] at phaseE
  simp only [reverseProgram,p.1,p.2.1,phaseE,post'.1,true_and]
  change _ ∧ (Win _ _ ↔ (toSparse (fromGarden s)).True)
  refine ⟨?_,garden_iff_3cnf s⟩
  have h := Nat.add_le_add (Nat.add_le_add p.2.2 cost) (Nat.le_trans post'.2 upper)
  exact Nat.add_le_add_right h 4

end GardenQBF

/-! ## SparseTime -/

namespace GardenQBF
open GardenSearch DyadicGarden Hackengarden NormalGarden

def clauseBits (c : Clause) := (c.map fun l => bitlen l.idx+2).sum
def sparseBits (s : SparseQ) := 1+s.flags.length+s.clauses.length+(s.clauses.map clauseBits).sum

private theorem clause_len (c : Clause) : c.length≤clauseBits c := by
  induction c with
  | nil => simp [clauseBits]
  | cons l c ih => simp only [clauseBits,List.map_cons,List.sum_cons,List.length_cons] at *; omega

private theorem clause_room (s : SparseQ) (c : Clause) (mem : c∈s.clauses) : c.length≤sparseBits s := by
  have h (xs : CNF) (hc : c∈xs) : clauseBits c≤(xs.map clauseBits).sum := by
    induction xs with
    | nil => cases hc
    | cons a xs ih =>
      rcases List.mem_cons.1 hc with rfl|ht
      · simp
      · have z := ih ht; simp only [List.map_cons,List.sum_cons]; omega
  have a := h _ mem; have l := clause_len c
  unfold sparseBits; omega

def containsT (c : Clause) (q : Lit) := someTest (fun l => (⟨decide (l=q),5⟩ : Work Bool)) c

private theorem contains_time (c : Clause) (q : Lit) :
    (containsT c q).value=decide (q∈c) ∧ (containsT c q).ticks≤1+c.length*7 := by
  induction c with
  | nil => simp [containsT,someTest]
  | cons l c ih =>
    by_cases eq : l=q
    · subst l; simp [containsT,someTest]; omega
    · change (someTest _ (l::c)).value=_ ∧ _
      simp only [containsT,someTest,eq,decide_false,Bool.false_eq_true,if_false,List.length_cons,List.mem_cons]
      change (containsT c q).value=decide (q=l ∨ q∈c) ∧ 5+(containsT c q).ticks+2≤_
      simp only [Ne.symm eq,false_or,ih.1,true_and]; omega

def autoT (n : Nat) (c : Clause) := someTest (fun l =>
  let v := containsT c ⟨l.idx,!l.pos⟩
  (⟨(decide (n≤l.idx) && !l.pos) || v.value,v.ticks+8⟩ : Work Bool)) c

theorem auto_time (n : Nat) (c : Clause) :
    (autoT n c).value=automatic n c ∧ (autoT n c).ticks≤1+c.length*(c.length*7+11) := by
  have entry (l : Lit) := contains_time c ⟨l.idx,!l.pos⟩
  have v := some_test (fun l : Lit =>
    let a := containsT c ⟨l.idx,!l.pos⟩
    (⟨(decide (n≤l.idx) && !l.pos) || a.value,a.ticks+8⟩ : Work Bool)) c
    (c:=c.length*7+9) (fun l _ => by have a := (entry l).2; dsimp only; omega)
  refine ⟨?_,v.2⟩
  change (someTest _ _).value=_
  rw [v.1]; simp only [automatic,(fun l => (entry l).1)]

def denseCellT (n : Nat) (c : Clause) (j : Nat) : Work (Option Bool) :=
  let i := n-1-j
  let p := containsT c ⟨i,true⟩
  let b := containsT c ⟨i,false⟩
  ⟨if p.value then some true else if b.value then some false else none,p.ticks+b.ticks+5⟩

private theorem dense_cell (n : Nat) (c : Clause) (j : Nat) :
    (denseCellT n c j).value=incidence n c j ∧ (denseCellT n c j).ticks≤7+14*c.length := by
  have p := contains_time c ⟨n-1-j,true⟩
  have b := contains_time c ⟨n-1-j,false⟩
  simp only [denseCellT,p.1,b.1,decide_eq_true_eq,incidence,true_and]; omega

def rowsT (n : Nat) : CNF → Work (List (List (Option Bool)))
  | [] => ⟨[],1⟩
  | c::cs =>
    let r := rowsT n cs
    let a := autoT n c
    if a.value then ⟨r.value,r.ticks+a.ticks+4⟩
    else let row := visitMap (denseCellT n c) (List.range n)
         ⟨row.value::r.value,r.ticks+a.ticks+row.ticks+2*n+5⟩

def rowBound (N : Nat) := 8+N*(7*N+11)+N*(10+14*N)+2*N

theorem rows_time (cs : CNF) (n N : Nat) (nv : n≤N) (small : ∀ c∈cs,c.length≤N) :
    (rowsT n cs).value=((cs.filter (fun c => !automatic n c)).map (fun c => (List.range n).map (incidence n c))) ∧
    (rowsT n cs).ticks≤1+cs.length*rowBound N := by
  induction cs with
  | nil => simp [rowsT]
  | cons c cs ih =>
    have prev := ih (fun b hb => small b (.tail _ hb))
    have l := small c (.head _)
    have a := auto_time n c
    have t := visit_map (List.range n) (denseCellT n c) (fun j _ => (dense_cell n c j).2)
    have lo := Nat.mul_le_mul l (show c.length*7+11≤7*N+11 by omega)
    have hi := Nat.mul_le_mul nv (show 7+14*c.length+3≤10+14*N by omega)
    have indx := t.2; rw [List.length_range] at indx
    have cap : (autoT n c).ticks+(visitMap (denseCellT n c) (List.range n)).ticks+2*n+5≤rowBound N := by
      unfold rowBound; omega
    cases e : automatic n c <;>
      simp only [rowsT,a.1,e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.filter_cons,
        List.map_cons,prev.1,t.1,(fun j => (dense_cell n c j).1),true_and,List.length_cons] <;>
      rw [Nat.succ_mul cs.length] <;> omega

def prepareFormula (s : SparseQ) : Work QCNF :=
  let n := s.flags.length
  let r := rowsT n s.clauses
  ⟨⟨s.flags.reverse.map (!·),r.value⟩,r.ticks+8*n+4⟩

theorem prepared_formula (s : SparseQ) :
    (prepareFormula s).value=toFinite s ∧ (prepareFormula s).ticks≤5+sparseBits s*rowBound (sparseBits s)+8*sparseBits s := by
  have b : s.flags.length≤sparseBits s ∧ s.clauses.length≤sparseBits s := by unfold sparseBits; omega
  have r := rows_time s.clauses s.flags.length (sparseBits s) b.1 (clause_room s)
  simp only [prepareFormula,toFinite,liveRows,r.1,true_and]
  have h := Nat.mul_le_mul_right (rowBound (sparseBits s)) b.2
  omega

end GardenQBF

/-! ## Classification -/

namespace GardenQBF
open GardenSearch Hackengarden NormalGarden

structure BinaryGarden where
  redWords : List (List Bool)
  blueWords : List (List Bool)

def BinaryGarden.position (g : BinaryGarden) : Position :=
  ⟨g.redWords.map (fun bs => readNat bs-1),g.blueWords.map (fun bs => readNat bs-1),[]⟩

def forwardProgram (q : SparseQ) : Work BinaryGarden :=
  let f := prepareFormula q
  let a := uniformHand f.value true
  let b := uniformHand f.value false
  ⟨⟨a.value,b.value⟩,f.ticks+a.ticks+b.ticks+4⟩

def handBound (n : Nat) := (4*n+1)*(70*(7*n+7)+12)+20*(2*n+1)+
    (1+((4*n+1)*(7*n+8))*(1+2*n+n*n+10))+2*n+3

def forwardBound (n : Nat) := 5+n*rowBound n+8*n+2*handBound n+4

private theorem uniform_params (s : SparseQ) :
    let f := toFinite s
    let n := sparseBits s
    f.quantifiers.length≤n ∧ f.rows.length≤n ∧ formulaSize f≤1+2*n+n*n := by
  let m := s.flags.length
  let rows := liveRows s
  have a : rows.length≤s.clauses.length := List.length_filter_le _ _
  have n : m≤sparseBits s ∧ s.clauses.length≤sparseBits s := by unfold sparseBits m; omega
  have lens (rs : CNF) :
      ((rs.map (fun c => (List.range m).map (incidence m c))).map List.length).sum=rs.length*m := by
    induction rs with
    | nil => simp
    | cons c rs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,List.length_map,List.length_range,ih,Nat.succ_mul,Nat.add_comm]
  have l := lens rows
  have b := Nat.mul_le_mul (Nat.le_trans a n.2) n.1
  simp only [toFinite,formulaSize,List.length_map,List.length_reverse]
  change m≤sparseBits s ∧ rows.length≤_ ∧ 1+m+rows.length+_≤_
  change ((rows.map (fun c => (List.range m).map (incidence m c))).map List.length).sum=_ at l
  rw [l]; omega

private theorem hand_bound (q : SparseQ) (side : Bool) :
    (uniformHand (toFinite q) side).ticks≤handBound (sparseBits q) := by
  let f := toFinite q; let N := sparseBits q
  let n := f.quantifiers.length; let c := f.rows.length
  have p := uniform_params q
  change n≤N ∧ c≤N ∧ formulaSize f≤1+2*N+N*N at p
  have h := (uniform_hand f side).2
  change _≤(3*n+c+1)*(70*(5*n+2*c+7)+12)+20*(n+c+1)+
    (1+((3*n+c+1)*(5*n+2*c+8))*(formulaSize f+10))+n+c+3 at h
  have l : 3*n+c+1≤4*N+1 := by omega
  have a := Nat.mul_le_mul l (show 70*(5*n+2*c+7)+12≤70*(7*N+7)+12 by omega)
  have b := Nat.mul_le_mul (Nat.mul_le_mul l (show 5*n+2*c+8≤7*N+8 by omega))
    (show formulaSize f+10≤1+2*N+N*N+10 by omega)
  change (uniformHand f side).ticks≤handBound N
  unfold handBound; omega

private theorem hand_decoded (f : QCNF) (side : Bool) :
    (uniformHand f side).value.map (fun bs => readNat bs-1) =
      (if side then red f.toInstance else blue f.toInstance) := by
  have h := congrArg (List.map (fun x : Nat => x-1)) (uniform_hand f side).1
  simpa [List.map_map,Function.comp_def] using h

theorem forward_program (q : SparseQ) :
    let r := forwardProgram q
    r.value.position=sparseGarden q ∧ r.ticks≤forwardBound (sparseBits q) ∧
    (q.True ↔ Win r.value.position) ∧ r.value.redWords.length=r.value.blueWords.length := by
  have prep := prepared_formula q
  have e : (forwardProgram q).value.position=sparseGarden q := by
    simp only [forwardProgram,BinaryGarden.position,prep.1,hand_decoded]
    rfl
  have a := hand_bound q true
  have b := hand_bound q false
  have bal := balanced (toFinite q).toInstance
  have lenR := congrArg List.length (hand_decoded (toFinite q) true)
  have lenB := congrArg List.length (hand_decoded (toFinite q) false)
  simp only [List.length_map,if_true,Bool.false_eq_true,if_false] at lenR lenB
  refine ⟨e,?_,e ▸ sparse_to_garden q,?_⟩
  · simp only [forwardProgram,prep.1,forwardBound]; omega
  · simp only [forwardProgram,prep.1]; omega

/-- Both uniform reductions in one theorem. The external QSAT theorem supplies
    the conventional PSPACE-complete reference problem. -/
theorem reductions :
    (∀ q : SparseQ, let f := forwardProgram q
      (q.True ↔ NormalGarden.Win f.value.position) ∧ f.value.redWords.length=f.value.blueWords.length ∧
        f.ticks≤forwardBound (sparseBits q)) ∧
    (∀ s : DyadicGarden.Input, let q := reverseProgram s
      (DyadicGarden.Win (DyadicGarden.gridRules (DyadicGarden.grid s)) (DyadicGarden.position s) ↔ q.value.True) ∧
        (∀ c∈q.value.clauses,c.length≤3) ∧ q.ticks≤reverseBound (DyadicGarden.inputBits s)) := by
  constructor
  · intro q; have h := forward_program q; exact ⟨h.2.2.1,h.2.2.2,h.2.1⟩
  · intro s; have h := reverse_program s
    refine ⟨h.2.2,?_,h.2.1⟩
    rw [h.1]; exact (sparse_size _).2.2

end GardenQBF

/-! ## Outcomes -/

namespace GardenQBF
open Hackengarden NormalGarden GardenFormula

def flip (s : Position) : Position := ⟨s.own,s.opposite,s.heaps⟩

/-- Even an empty source is mapped to an instance on which Right wins first. -/
def promisedSource (q : SparseQ) : SparseQ :=
  if q.flags=[] ∧ liveRows q=[] then ⟨[true],[]⟩ else q

private theorem empty_source (q : SparseQ) (h : q.flags=[] ∧ liveRows q=[]) : q.True := by
  apply (sparse_finite _).2
  change eval _ _ _
  have eq : toFinite q=⟨[],[]⟩ := by simp [toFinite,h.1,h.2]
  rw [eq]; exact (evalBool_correct _ _ _).1 (by decide)

private theorem promised_ok (q : SparseQ) : q.True ↔ (promisedSource q).True := by
  unfold promisedSource; split
  next empty => exact ⟨fun _ => ⟨true,fun _ h => by cases h⟩,fun _ => empty_source q empty⟩
  next => rfl

theorem promised_reduction (q : SparseQ) :
    let g := (forwardProgram (promisedSource q)).value.position
    (q.True ↔ Win g) ∧ Win (flip g) ∧ g.own.length=g.opposite.length ∧ g.heaps=[] := by
  let q' := promisedSource q
  let f := toFinite q'
  have p := forward_program q'
  have non : 0<f.toInstance.n ∨ 0<f.toInstance.c := by
    change 0<(toFinite (promisedSource q)).toInstance.n ∨ 0<(toFinite (promisedSource q)).toInstance.c
    unfold promisedSource; split
    next => decide
    next bad =>
      simp only [toFinite,QCNF.toInstance,List.length_map,List.length_reverse]
      by_cases z : q.flags=[]
      · have nz : liveRows q≠[] := fun h => bad ⟨z,h⟩
        right; exact List.length_pos_iff.2 nz
      · left; exact List.length_pos_iff.2 z
  refine ⟨(promised_ok q).trans p.2.2.1,?_,?_,rfl⟩
  · change Win (flip (forwardProgram q').value.position)
    rw [p.1]; exact right_wins f.toInstance non
  · change _=_
    have e := p.2.2.2
    simpa [BinaryGarden.position] using e.symm

def mixedDecide (s : DyadicGarden.Mixed) := if s.oppNums.sum<s.ownNums.sum then true
  else if s.ownNums.sum=s.oppNums.sum then DyadicGarden.solve s.garden else false

theorem arbitrary_stems (d : Nat) (s : DyadicGarden.Mixed) :
    mixedDecide s=true ↔ DyadicGarden.MixedWin d s := by
  rw [DyadicGarden.pure_numbers]
  by_cases h : s.oppNums.sum<s.ownNums.sum
  · simp [mixedDecide,h]
  · by_cases e : s.ownNums.sum=s.oppNums.sum <;> simp [mixedDecide,h,e,DyadicGarden.dyadic_solver d]

def exampleCNF : CNF := [[⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩,⟨1,false⟩]]
def exampleQ (exFirst : Bool) : SparseQ := ⟨[exFirst,!exFirst],exampleCNF⟩

theorem sample_outcomes :
    Win (forwardProgram (exampleQ false)).value.position ∧
    ¬Win (forwardProgram (exampleQ true)).value.position := by
  have yes := (sparse_finite (exampleQ false)).2 ((evalBool_correct _ _ _).1 (by decide))
  have no : ¬(exampleQ true).True := by
    intro h; have got := (evalBool_correct _ _ _).2 ((sparse_finite _).1 h)
    have off : evalBool (toFinite (exampleQ true)).toInstance (toFinite (exampleQ true)).toInstance.n (fun _ => false)=false := by decide
    exact Bool.noConfusion (off.symm.trans got)
  exact ⟨(forward_program _).2.2.1.1 yes,fun h => no ((forward_program _).2.2.1.2 h)⟩

theorem example_heights :
    let g := (forwardProgram (exampleQ false)).value
    g.redWords.map readNat=[129,1049331,1050721,1050769,1049783,1052891] ∧
    g.blueWords.map readNat=[1,1049338,1050786,1050818,1049784,1052892] := by decide

end GardenQBF

/-! ## Polynomial -/

namespace GardenQBF
open Hackengarden DyadicGarden

/-- Polynomial bounds with nonnegative integer coefficients. -/
inductive BoundPoly where
  | constant (n : Nat) | input | plus (p q : BoundPoly) | times (p q : BoundPoly)
deriving Repr

instance (n : Nat) : OfNat BoundPoly n := ⟨.constant n⟩
instance : Add BoundPoly := ⟨.plus⟩
instance : Mul BoundPoly := ⟨.times⟩

def BoundPoly.eval (n : Nat) : BoundPoly→Nat
  | .constant c => c | .input => n | .plus p q => p.eval n+q.eval n | .times p q => p.eval n*q.eval n

def BoundPoly.degree : BoundPoly→Nat
  | .constant _ => 0 | .input => 1 | .plus p q => max p.degree q.degree | .times p q => p.degree+q.degree

def forwardPoly : BoundPoly :=
  let n := BoundPoly.input
  let row := 8+n*(7*n+11)+n*(10+14*n)+2*n
  let hand := (4*n+1)*(70*(7*n+7)+12)+20*(2*n+1)+(1+((4*n+1)*(7*n+8))*(1+2*n+n*n+10))+2*n+3
  5+n*row+8*n+2*hand+4

def treePoly : BoundPoly :=
  let n := BoundPoly.input
  let d := 4*n
  let M := 1+n*(3*d+4)
  let score := 1+d*(M+1)
  let face := 1+n*(M+(1+n*(M+2))+2)
  let legal := 1+n*(M+2*(1+3*d)+3)
  (n+1)*(8+score+face+legal)

def reversePoly : BoundPoly :=
  let n := BoundPoly.input
  let S := treePoly
  let w := 8*n
  let post := 20+n*(3*w+4)+2*(n*w)+S*(2*S+61)
  (40+60*n+n*(9*n+5))+(32*S+8*n+16)+post+4

theorem polynomial_degrees : forwardPoly.degree=4 ∧ treePoly.degree=5 ∧ reversePoly.degree=10 := by decide

/-- Explicit polynomial witnesses for both many-one reductions. -/
theorem quantified_cnf_equivalence :
    (∀ q : SparseQ, (q.True ↔ NormalGarden.Win (forwardProgram q).value.position) ∧
      (forwardProgram q).ticks≤forwardPoly.eval (sparseBits q)) ∧
    (∀ s : Input, (Win (gridRules (grid s)) (position s) ↔ (reverseProgram s).value.True) ∧
      (reverseProgram s).ticks≤reversePoly.eval (inputBits s)) := by
  constructor
  · intro q; have h := reductions.1 q; exact ⟨h.1,h.2.2⟩
  · intro s; have h := reductions.2 s; exact ⟨h.1,h.2.2⟩

end GardenQBF

/-! ## OrdinalPlay -/

namespace DyadicGarden
open SuitedGame GardenFormula

inductive Blossom where
  | zero | own (mag : Nat) | opposite (mag : Nat)
deriving DecidableEq

inductive BlossomMove (R : Rules) : Blossom→Blossom→Prop
  | fade {m} : R.down m none → BlossomMove R (.own m) .zero
  | shrink {m x} : R.down m (some x) → BlossomMove R (.own m) (.own x)
  | grow {m x} : R.up m x → BlossomMove R (.opposite m) (.opposite x)

/-- The recursive option rule for an ordinal sum with nimber base. A base option
    discards the entire upper game. An upper-game option preserves the base. -/
inductive OrdinalMove (R : Rules) : Nat × Blossom → Nat × Blossom → Prop
  | base {h b v} : v<h → OrdinalMove R (h,b) (v,.zero)
  | upper {h b b'} : BlossomMove R b b' → OrdinalMove R (h,b) (h,b')

inductive Part where
  | heap (h : Nat) | own (f : Flower) | opposite (f : Flower)

def Part.coordinates : Part→ Nat × Blossom
  | .heap h => (h,.zero)
  | .own f => (f.mask+1,.own f.mag)
  | .opposite f => (f.mask+1,.opposite f.mag)

inductive Remove : Part → Pos → Pos → Prop
  | heap {p a b hs rs} : Pick p hs rs → Remove (.heap p) ⟨a,b,hs⟩ ⟨a,b,rs⟩
  | own {f a b rs hs} : Pick f b rs → Remove (.own f) ⟨a,b,hs⟩ ⟨a,rs,hs⟩
  | opposite {f a b rs hs} : Pick f a rs → Remove (.opposite f) ⟨a,b,hs⟩ ⟨rs,b,hs⟩

def insertPart (c : Part) (s : Pos) : Pos := match c with
  | .heap h => ⟨s.op,s.ow,h::s.hs⟩
  | .own f => ⟨s.op,f::s.ow,s.hs⟩
  | .opposite f => ⟨f::s.op,s.ow,s.hs⟩

def SumOption (R : Rules) (s t : Pos) := ∃ c c' rest, Remove c s rest ∧
  OrdinalMove R c.coordinates c'.coordinates ∧ t=reversePos (insertPart c' rest)

theorem move_is_ordinal_sum (R : Rules) (s t : Pos) : Move R s t ↔ SumOption R s t := by
  constructor
  · intro h
    cases h with
    | @bare a b hs rs p v cut lt => exact ⟨.heap p,.heap v,_,.heap cut,.base lt,rfl⟩
    | @own a b hs rs f v cut le => exact ⟨.own f,.heap v,_,.own cut,.base (Nat.lt_succ_of_le le),rfl⟩
    | @opp a b hs rs f v cut le => exact ⟨.opposite f,.heap v,_,.opposite cut,.base (Nat.lt_succ_of_le le),rfl⟩
    | @fade a b hs rs f cut h => exact ⟨.own f,.heap (f.mask+1),_,.own cut,.upper (.fade h),rfl⟩
    | @shrink a b hs rs f n cut h => exact ⟨.own f,.own ⟨f.mask,n⟩,_,.own cut,.upper (.shrink h),rfl⟩
    | @grow a b hs rs f n cut h => exact ⟨.opposite f,.opposite ⟨f.mask,n⟩,_,.opposite cut,.upper (.grow h),rfl⟩
  · rintro ⟨c,c',rest,rem,move,rfl⟩
    cases rem with
    | heap p =>
      cases c' with
      | heap h => cases move with
        | base lt => exact .bare p lt
        | upper h => cases h
      | own f => rcases f with ⟨m,n⟩; cases move with | upper h => cases h
      | opposite f => rcases f with ⟨m,n⟩; cases move with | upper h => cases h
    | own p =>
      cases c' with
      | heap h => cases move with
        | base lt => exact .own p (Nat.le_of_lt_succ lt)
        | upper h => cases h with | fade step => exact .fade p step
      | own f =>
        rcases f with ⟨m,n⟩; cases move with | upper h => cases h with | shrink step => exact .shrink p step
      | opposite f =>
        rcases f with ⟨m,n⟩; cases move with | upper h => cases h
    | opposite p =>
      cases c' with
      | heap h => cases move with
        | base lt => exact .opp p (Nat.le_of_lt_succ lt)
        | upper h => cases h
      | own f =>
        rcases f with ⟨m,n⟩; cases move with | upper h => cases h
      | opposite f =>
        rcases f with ⟨m,n⟩; cases move with | upper h => cases h with | grow step => exact .grow p step

theorem ordinary_win (R : Rules) (s : Pos) : Win R s ↔ ∃ t,SumOption R s t ∧ ¬Win R t := by
  simp only [←move_is_ordinal_sum,win_iff R s]

end DyadicGarden

/-! ## Public theorem axiom audit -/

#print axioms XorBounds.le_upper
#print axioms XorBounds.lower_le
#print axioms XorBounds.upper_attained
#print axioms XorBounds.lower_attained
#print axioms XorBounds.matching_reply
#print axioms XorBounds.echo
#print axioms XorBounds.lower_eq_zero_iff
#print axioms XorBounds.xor_cross
#print axioms XorBounds.upper_mono
#print axioms XorBounds.lower_mono
#print axioms XorBounds.upper_project
#print axioms XorBounds.lower_project
#print axioms XorBounds.odd_lower_even
#print axioms XorBounds.bit_div_mod
#print axioms XorBounds.lower_disjoint
#print axioms XorBounds.xor_add_identity
#print axioms XorBounds.disjoint_fixed
#print axioms XorBounds.clause_floor
#print axioms XorBounds.separate_parity
#print axioms XorBounds.upper_zero
#print axioms XorBounds.upper_fits
#print axioms XorBounds.block_div
#print axioms XorBounds.block_mod
#print axioms XorBounds.split_block
#print axioms XorBounds.xor_block
#print axioms XorBounds.upper_tagged
#print axioms XorBounds.lower_tagged
#print axioms XorBounds.echo_off_tag
#print axioms XorBounds.positive_attack
#print axioms SuitedGame.Card.high
#print axioms SuitedGame.Pick.length
#print axioms SuitedGame.Pick.count_eq
#print axioms SuitedGame.matched_round
#print axioms SuitedGame.suit_equivalence
#print axioms SuitedGame.extreme_mono
#print axioms SuitedGame.legal_iff_extreme
#print axioms SuitedGame.tagged_legal_iff_suited
#print axioms VariableGates.full_xor
#print axioms VariableGates.full_upper
#print axioms VariableGates.capped_round
#print axioms VariableGates.upper_low
#print axioms VariableGates.lower_low
#print axioms VariableGates.clear_single
#print axioms VariableGates.split_band
#print axioms VariableGates.existential_gate
#print axioms VariableGates.universal_open
#print axioms VariableGates.universal_close
#print axioms VariableGates.cap_next
#print axioms VariableGates.close_first_loses
#print axioms GardenFormula.scale
#print axioms GardenFormula.level_lt
#print axioms GardenFormula.reply_suit
#print axioms GardenFormula.bits_lt
#print axioms GardenFormula.bits_spec
#print axioms GardenFormula.allowed_literal
#print axioms GardenFormula.high_bit
#print axioms GardenFormula.clause_witness
#print axioms GardenFormula.T_pow
#print axioms GardenFormula.S_pow
#print axioms GardenFormula.existential_step
#print axioms GardenFormula.open_step
#print axioms GardenFormula.close_step
#print axioms GardenFormula.close_below
#print axioms GardenFormula.open_below
#print axioms GardenFormula.ex_constraints
#print axioms GardenFormula.decreasing
#print axioms GardenFormula.card_valid
#print axioms GardenFormula.reply_perm
#print axioms GardenFormula.pick_perm
#print axioms GardenFormula.pick_erase
#print axioms GardenFormula.strategy_tree
#print axioms GardenFormula.run_strategy
#print axioms GardenFormula.run_actions
#print axioms GardenFormula.run_positive
#print axioms GardenFormula.run_entry
#print axioms GardenFormula.run_order
#print axioms GardenFormula.committed_cons
#print axioms GardenFormula.existential_witness
#print axioms GardenFormula.universal_witness
#print axioms GardenFormula.no_future_gate
#print axioms GardenFormula.online
#print axioms GardenFormula.eval_of_online
#print axioms GardenFormula.win_implies_true
#print axioms GardenFormula.wins_perm
#print axioms GardenFormula.fixed_round
#print axioms GardenFormula.literal_fixed
#print axioms GardenFormula.serve
#print axioms GardenFormula.entry_scale
#print axioms GardenFormula.ex_pass
#print axioms GardenFormula.ex_negative
#print axioms GardenFormula.old_suit
#print axioms GardenFormula.clause_suit_odd
#print axioms GardenFormula.split_clauses
#print axioms GardenFormula.hand_next
#print axioms GardenFormula.hand_split
#print axioms GardenFormula.fresh_hand
#print axioms GardenFormula.true_implies_win
#print axioms GardenFormula.true_iff_suited_win
#print axioms GardenFormula.pick_map
#print axioms GardenFormula.pick_map_inv
#print axioms GardenFormula.wins_map
#print axioms GardenFormula.masks_fit
#print axioms GardenFormula.balanced_encoding
#print axioms GardenFormula.true_iff_tagged
#print axioms NormalGarden.pick_sum
#print axioms NormalGarden.xlc
#print axioms NormalGarden.xrc
#print axioms NormalGarden.xzero
#print axioms NormalGarden.move_lt
#print axioms NormalGarden.win_iff
#print axioms NormalGarden.nim_pick
#print axioms NormalGarden.nim_append
#print axioms NormalGarden.nim_target
#print axioms NormalGarden.bare_wins
#print axioms NormalGarden.stems_pick
#print axioms NormalGarden.owner_zero_move
#print axioms NormalGarden.one_color
#print axioms NormalGarden.lex_chain
#print axioms NormalGarden.more_wins
#print axioms NormalGarden.cuts_win
#print axioms NormalGarden.tall_cuts
#print axioms NormalGarden.full_iff_cuts
#print axioms BareWrapper.choose_cons
#print axioms BareWrapper.small_pick
#print axioms BareWrapper.small_cons
#print axioms BareWrapper.rnd_fits
#print axioms BareWrapper.high_round
#print axioms BareWrapper.high_small
#print axioms BareWrapper.high_small_eq
#print axioms BareWrapper.lifted_iff
#print axioms BareWrapper.high_lead
#print axioms BareWrapper.lower0
#print axioms BareWrapper.upper_swap
#print axioms BareWrapper.low_reset
#print axioms BareWrapper.seed_win
#print axioms BareWrapper.seed_loss
#print axioms BareWrapper.zero_start_iff
#print axioms Hackengarden.base_equiv
#print axioms Hackengarden.suit_bound
#print axioms Hackengarden.physical_bound
#print axioms Hackengarden.small_A
#print axioms Hackengarden.small_B
#print axioms Hackengarden.small_seed
#print axioms Hackengarden.separation
#print axioms Hackengarden.balanced
#print axioms Hackengarden.qbf_iff_normal_play
#print axioms Hackengarden.card_count
#print axioms Hackengarden.stem_bound
#print axioms Hackengarden.encode_correct
#print axioms NormalGarden.transport_pick
#print axioms NormalGarden.pick_append
#print axioms NormalGarden.append_pick
#print axioms NormalGarden.split_pick
#print axioms NormalGarden.mirror_heaps
#print axioms NormalGarden.cancel_pairs
#print axioms NormalGarden.prune_spec
#print axioms NormalGarden.prune_equiv
#print axioms NormalGarden.behind_only
#print axioms NormalGarden.any_spec
#print axioms NormalGarden.cuts_perm
#print axioms NormalGarden.cutDec_correct
#print axioms NormalGarden.solve_correct
#print axioms Hackengarden.evalBool_correct
#print axioms Hackengarden.forall_exists_example
#print axioms Hackengarden.exists_forall_example
#print axioms GardenSearch.answer_two
#print axioms GardenSearch.child_smaller
#print axioms GardenSearch.child_bounded
#print axioms GardenSearch.enumerate_child
#print axioms GardenSearch.full_result
#print axioms GardenSearch.result_succ
#print axioms GardenSearch.steps_trans
#print axioms GardenSearch.run
#print axioms GardenSearch.step_ok
#print axioms GardenSearch.steps_ok
#print axioms GardenSearch.word_roundtrip
#print axioms GardenSearch.word_size
#print axioms GardenSearch.list_roundtrip
#print axioms GardenSearch.list_size
#print axioms GardenSearch.frame_roundtrip
#print axioms GardenSearch.stack_roundtrip
#print axioms GardenSearch.stack_len
#print axioms GardenSearch.state_roundtrip
#print axioms GardenSearch.state_size
#print axioms GardenSearch.search_space
#print axioms GardenSearch.root_bounds
#print axioms GardenSearch.unit_space
#print axioms Hackengarden.right_wins
#print axioms Hackengarden.payload_digit_correct
#print axioms Hackengarden.high_digit_correct
#print axioms Hackengarden.inc_value
#print axioms Hackengarden.digits_value
#print axioms Hackengarden.flowerWord_correct
#print axioms Hackengarden.digitWire_correct
#print axioms Hackengarden.candidates_len
#print axioms Hackengarden.select_candidates
#print axioms Hackengarden.emitted_heights
#print axioms Hackengarden.encoder_wires
#print axioms Hackengarden.read_cell
#print axioms Hackengarden.read_wire
#print axioms Hackengarden.read_digits
#print axioms Hackengarden.add_one
#print axioms Hackengarden.run_bits
#print axioms Hackengarden.sequential_encoder
#print axioms DyadicGarden.pick_birth
#print axioms DyadicGarden.decreases
#print axioms DyadicGarden.win_iff
#print axioms DyadicGarden.lex3
#print axioms DyadicGarden.stems_pick
#print axioms DyadicGarden.one_color
#print axioms DyadicGarden.more_wins
#print axioms DyadicGarden.cancel_pairs
#print axioms DyadicGarden.bare_iff
#print axioms DyadicGarden.behind_only
#print axioms DyadicGarden.single_pick
#print axioms DyadicGarden.pair_win
#print axioms DyadicGarden.reorder
#print axioms DyadicGarden.facing_weakest
#print axioms DyadicGarden.own_weak_only
#print axioms DyadicGarden.facing_spec
#print axioms DyadicGarden.facing_reverse
#print axioms DyadicGarden.cancel_spec
#print axioms DyadicGarden.terminal_rule
#print axioms DyadicGarden.search_correct
#print axioms DyadicGarden.solve_correct
#print axioms DyadicGarden.left_bounds
#print axioms DyadicGarden.right_bounds
#print axioms DyadicGarden.grid_between
#print axioms DyadicGarden.dyadic_solver
#print axioms DyadicGarden.lift_value
#print axioms DyadicGarden.scaled_size
#print axioms DyadicGarden.unit_embedding
#print axioms DyadicGarden.qbf_iff_dyadic
#print axioms DyadicGarden.grid_covers
#print axioms DyadicGarden.alignment
#print axioms DyadicGarden.input_correct
#print axioms GardenSearch.Policy.child_facts
#print axioms GardenSearch.Policy.full_answer
#print axioms GardenSearch.Policy.Path.trans
#print axioms GardenSearch.Policy.run
#print axioms GardenSearch.Policy.step_ok
#print axioms GardenSearch.Policy.path_ok
#print axioms GardenSearch.Policy.space
#print axioms DyadicGarden.unpack_pack
#print axioms DyadicGarden.decoded_answer
#print axioms DyadicGarden.root_fits
#print axioms DyadicGarden.packed_answer
#print axioms DyadicGarden.dyadic_space
#print axioms DyadicGarden.root_decoded
#print axioms DyadicGarden.input_cardinalities
#print axioms GardenSearch.quantified_congr
#print axioms GardenSearch.quantified_const
#print axioms GardenSearch.quantified_dual
#print axioms GardenSearch.Policy.replay_correct
#print axioms DyadicGarden.number_drops
#print axioms DyadicGarden.number_can_reduce
#print axioms DyadicGarden.mixed_win_iff
#print axioms DyadicGarden.pure_numbers
#print axioms DyadicGarden.some_test
#print axioms DyadicGarden.stop_test
#print axioms DyadicGarden.child_test
#print axioms DyadicGarden.transcript_test
#print axioms DyadicGarden.alternating_input
#print axioms GardenQBF.any_eval
#print axioms GardenQBF.all_eval
#print axioms GardenQBF.word_digit
#print axioms GardenQBF.le_word
#print axioms GardenQBF.card_answer
#print axioms GardenQBF.tag_spec
#print axioms GardenQBF.tagged_bounds
#print axioms GardenQBF.tagged_correct
#print axioms GardenQBF.word_unique
#print axioms GardenQBF.key_eval
#print axioms GardenQBF.cut_word
#print axioms GardenQBF.score_eval
#print axioms GardenQBF.face_eval
#print axioms GardenQBF.build_eval
#print axioms GardenQBF.quantified_length
#print axioms GardenQBF.garden_iff_qbf
#print axioms GardenQBF.key_size
#print axioms GardenQBF.compare_size
#print axioms GardenQBF.matrix_bound
#print axioms GardenQBF.reverse_size
#print axioms GardenQBF.single_congr
#print axioms GardenQBF.block_single
#print axioms GardenQBF.flatten_quantifiers
#print axioms GardenQBF.ordinary_qbf
#print axioms GardenQBF.ordinary_reverse
#print axioms GardenQBF.linear_flat
#print axioms GardenQBF.linear_size
#print axioms GardenQBF.prefix_length
#print axioms GardenQBF.gate_cnf
#print axioms GardenQBF.trace_size
#print axioms GardenQBF.gate_count
#print axioms GardenQBF.trace_head
#print axioms GardenQBF.gate_sound
#print axioms GardenQBF.gate_complete
#print axioms GardenQBF.matrix_gates
#print axioms GardenQBF.tseitin_equiv
#print axioms GardenQBF.cnf_correct
#print axioms GardenQBF.sparse_size
#print axioms GardenQBF.garden_iff_3cnf
#print axioms GardenQBF.sparse_finite
#print axioms GardenQBF.sparse_to_garden
#print axioms GardenQBF.finite_to_three
#print axioms GardenQBF.emit_tree
#print axioms GardenQBF.uniform_reverse
#print axioms GardenQBF.copied
#print axioms GardenQBF.write_gates
#print axioms GardenQBF.write_clauses
#print axioms GardenQBF.write_three
#print axioms Hackengarden.visit_map
#print axioms Hackengarden.made_slots
#print axioms Hackengarden.uniform_hand
#print axioms GardenQBF.cancel_time
#print axioms GardenQBF.prepared_root
#print axioms GardenQBF.flattened
#print axioms GardenQBF.prefix_time
#print axioms GardenQBF.post_time
#print axioms GardenQBF.reverse_program
#print axioms GardenQBF.auto_time
#print axioms GardenQBF.rows_time
#print axioms GardenQBF.prepared_formula
#print axioms GardenQBF.forward_program
#print axioms GardenQBF.reductions
#print axioms GardenQBF.promised_reduction
#print axioms GardenQBF.arbitrary_stems
#print axioms GardenQBF.sample_outcomes
#print axioms GardenQBF.example_heights
#print axioms GardenQBF.polynomial_degrees
#print axioms GardenQBF.quantified_cnf_equivalence
#print axioms DyadicGarden.move_is_ordinal_sum
#print axioms DyadicGarden.ordinary_win
