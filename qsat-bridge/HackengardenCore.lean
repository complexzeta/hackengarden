import Std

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
