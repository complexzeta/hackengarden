import UnaryRounds

/-! Bounded suit labels. A tag consists of the label, its bitwise complement
within the chosen width, and one trailing zero. -/
namespace UnaryGarden.Tags
open XorBounds SuitedGame GardenFormula

def word (w i : Nat) := block w i (top w-i)
def code (w i : Nat) := 2*word w i

theorem code_bound {w i : Nat} (hi : i < 2^w) : code w i < 2*(2^w)*(2^w) := by
  have bound : top w < 2^w := by unfold top; have := Nat.two_pow_pos w; omega
  have hm := Nat.mul_le_mul_left (2^w) (show i+1 ≤ 2^w by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  unfold code word block
  rw [Nat.mul_assoc]
  omega

/-- Containment compares both the labels and their fixed-width complements. -/
theorem antichain {w i j : Nat} (hi : i<2^w) (hj : j<2^w)
    (sub : code w i &&& code w j = code w i) : i=j := by
  have fit : top w < 2^w := by unfold top; have := Nat.two_pow_pos w; omega
  have h := congrArg (· / 2) sub
  simp only [Nat.and_div_two,code] at h
  have half (k : Nat) : 2*k/2=k := by omega
  simp only [half] at h
  have high := congrArg (· / 2^w) h
  have low := congrArg (· % 2^w) h
  simp only [Nat.and_div_two_pow,word,block_div _ _ _ (show top w-i<2^w by omega),
    block_div _ _ _ (show top w-j<2^w by omega)] at high
  simp only [Nat.and_mod_two_pow,word,block_mod _ _ _ (show top w-i<2^w by omega),
    block_mod _ _ _ (show top w-j<2^w by omega)] at low
  have a := Nat.and_le_right (n:=i) (m:=j)
  have b := Nat.and_le_right (n:=top w-i) (m:=top w-j)
  rw [high] at a
  rw [low] at b
  unfold top at *
  omega

theorem echo_strict {w i j : Nat} (hi : i<2^w) (hj : j<2^w) (hne : i≠j) :
    code w i < upper (code w j) (lower (code w j) (code w i)) := by
  let t := code w i
  let u := code w j
  let y := lower u t
  have hd : y &&& u = 0 := lower_disjoint _ _
  have hu : upper u y = y ^^^ u := upper_disjoint hd
  have sub : (upper u y) &&& u = u := by
    rw [hu]
    apply Nat.eq_of_testBit_eq
    intro k
    have h := congrArg (fun a : Nat => a.testBit k) hd
    simp only [Nat.testBit_and,Nat.zero_testBit] at h
    cases hy : y.testBit k <;> cases hb : u.testBit k <;> simp_all
  have ge : t ≤ upper u y := echo u u t (Nat.le_refl _)
  apply Nat.lt_of_le_of_ne ge
  intro eq
  rw [← eq, Nat.and_comm] at sub
  exact hne (antichain hj hi sub).symm

theorem positive_attack (w i x : Nat) (hx : 0<x) : code w i < upper (code w i) x := by
  have h := le_upper 1 (code w i) (code w i) (Nat.le_refl _)
  have m := upper_mono (code w i) 1 x hx
  rw [Nat.xor_comm,xor_one,if_neg (show code w i % 2 ≠ 1 by unfold code; omega)] at h
  omega

def mask (w : Nat) (a : Card d) := block d (code w a.suit) a.payload.val
theorem high (w : Nat) (a : Card d) : mask w a / 2^d = code w a.suit :=
  block_div _ _ _ a.payload.isLt

abbrev Unrestricted (w : Nat) {d : Nat} := @Wins (Card d) (fun _ _ => True)
  (fun a b x => lower (mask w b) (upper (mask w a) x))

def Fits (w : Nat) (xs : List (Card d)) := ∀ a∈xs, a.suit<2^w
private theorem fits_pick {a : Card d} (h : Fits w xs) (p : Pick a xs ys) :
    a.suit<2^w ∧ Fits w ys :=
  ⟨h _ ((pick_perm p).mem_iff.2 (.head _)),fun _ hb => h _ ((pick_perm p).mem_iff.2 (.tail _ hb))⟩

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
private def Pending (w d n : Nat) : Prop :=
  ∀ (xs ys : List (Card d)) (t y : Nat), ys.length = n → Owed xs ys t →
    code w t < y / 2^d →
    ∀ b ys', Pick b ys ys' → Unrestricted w xs ys' (lower (mask w b) y)

private theorem positive_of_pending (h : Pending w d n) {xs ys : List (Card d)}
    (hlen : ys.length = n) (bal : Balanced xs ys) (hx : 0 < x / 2^d) :
    Unrestricted w xs ys x := by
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
    apply h as' ys a.suit (upper (mask w a) x) hlen (after_open bal (.head _)) _ b bs hb
    rw [upper_project, high w a]
    exact positive_attack w a.suit _ hx

private theorem pending_all (w d n : Nat) : Pending w d n := by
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
      rw [lower_project, high w b, he]
      have hn := lower_eq_zero_iff (code w t) (y / 2^d)
      omega
    · obtain ⟨a, as', ha, same⟩ := echo_available owed hb he
      apply Wins.move ha
      intro c cs hc _
      apply ih as' bs t (upper (mask w a) (lower (mask w b) y)) small (after_echo owed hb ha same) _ c cs hc
      rw [upper_project, lower_project, high w a, high w b, same]
      exact Nat.lt_of_lt_of_le lead (echo _ _ _ (Nat.le_refl _))

private theorem deviation {a b : Card d} (bal : Balanced xs ys) (fx : Fits w xs) (fy : Fits w ys)
    (ha : Pick a xs xs') (hb : Pick b ys ys') (diff : a.suit ≠ b.suit) (hx : x < 2^d) :
    Unrestricted w xs' ys' (lower (mask w b) (upper (mask w a) x)) := by
  have owed := after_open bal ha
  obtain ⟨e, es, he, same⟩ := echo_available owed hb (Ne.symm diff)
  apply Wins.move he
  intro c cs hc _
  apply pending_all w d ys'.length es ys' a.suit _ rfl (after_echo owed hb he same) _ c cs hc
  rw [upper_project, lower_project, upper_project, high w e, high w b, high w a, same,
      Nat.div_eq_of_lt hx, upper_zero]
  exact echo_strict (fits_pick fx ha).1 (fits_pick fy hb).1 diff

theorem matched_round (w : Nat) {a b : Card d} (same : a.suit = b.suit) (hx : x < 2^d) :
    lower (mask w b) (upper (mask w a) x) = lower b.payload.val (upper a.payload.val x) := by
  unfold mask
  rw [upper_tagged _ _ _ _ a.payload.isLt hx, same]
  apply lower_tagged _ _ _ _ b.payload.isLt (upper_fits _ _ _ a.payload.isLt hx)

private theorem next_fits (a b : Card d) (hx : x < 2^d) :
    lower b.payload.val (upper a.payload.val x) < 2^d := by
  have h := lower_le (upper a.payload.val x) b.payload.val 0 (Nat.zero_le _)
  simp only [Nat.xor_zero] at h
  exact Nat.lt_of_le_of_lt h (upper_fits _ _ _ a.payload.isLt hx)

/-- The quadratic tag encoding enforces following suit
    in the numerical game. Both hands may repeat suits and payloads arbitrarily. -/
theorem suit_equivalence {xs ys : List (Card d)} (hbal : Balanced xs ys) (fx : Fits w xs) (fy : Fits w ys) (hinput : x < 2^d) :
    Unrestricted w xs ys x ↔ Suited xs ys x := by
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
        rw [matched_round w same hinput] at hf
        exact (ih bs.length (by omega) hs (fits_pick fx ha).2 (fits_pick fy hb).2 (next_fits _ _ hinput) rfl).1 hf
    · intro hw
      cases hw with
      | done hz => exact .done hz
      | @move a as' ars bs z ha replies =>
        apply Wins.move ha
        intro b br hb _
        by_cases same : a.suit = b.suit
        · have hl := hb.length
          have hs := after_match (after_open hbal ha) hb (Eq.symm same)
          rw [matched_round w same hinput]
          exact (ih br.length (by omega) hs (fits_pick fx ha).2 (fits_pick fy hb).2 (next_fits _ _ hinput) rfl).2 (replies b br hb same)
        · exact deviation hbal fx fy ha hb same hinput

end UnaryGarden.Tags
