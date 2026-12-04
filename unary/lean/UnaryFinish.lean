import UnaryClock

/-! Interface from full numerical rounds, including the final Boolean check,
to the high-digit rigidity theorem. -/
namespace UnaryGarden.Finish
open XorBounds Clock

structure Move where
  left : Nat
  right : Nat
  action : Action

/-- Agreement of high fields with the clock action (independent of all low digits). -/
def Implements (w d : Nat) (m : Move) : Prop :=
  match m.action with
  | .guard a => m.left/2^d = a ∧ m.right/2^d=a
  | .gate s t => m.left/2^d=top w-s ∧ m.right/2^d=top w-t

def play (x : Nat) : List Move → Nat
  | [] => x
  | m::ms => play (round m.left m.right x) ms

theorem play_high (w d x : Nat) (ms : List Move) (imp : ∀ m∈ms, Implements w d m) :
    play x ms / 2^d = run w (x/2^d) (ms.map Move.action) := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    have him := imp m (.head _)
    simp only [play,List.map_cons,run]
    rw [ih _ (fun z h => imp z (.tail _ h)),round_project]
    cases m with
    | mk a b act => cases act <;> obtain ⟨h,g⟩ := him <;> simp_all [step,gate]

private theorem play_le (ms : List Move) (x : Nat) (h : ∀ m∈ms, m.left < m.right) :
    play x ms ≤ x := by
  induction ms generalizing x with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    exact Nat.le_trans (ih _ (fun z hz => h z (.tail _ hz)))
      (matching_reply _ _ _ (Nat.le_of_lt (h _ (.head _))))

/-- Split an arbitrary complete play where it spends its final-test card.
If the result is positive, the suffix is empty, and the entire prefix has
the intended high stages, right up to the prescribed final low threshold. -/
theorem positive_trace {w d fullWidth start last initial threshold : Nat}
    {order : List (Nat × Nat)} (chain : Chain w start order last)
    (pre post : List Move)
    (init : initial/2^d=start) (th : threshold/2^d=last)
    (imp : ∀ m∈pre, Implements w d m) (valid : AllValid w (pre.map Move.action))
    (perm : (gates (pre.map Move.action)).Perm order)
    (strict : ∀ m∈pre++post, m.left<m.right)
    (hw : 0<fullWidth) (fit : initial≤top fullWidth) (size : threshold≤top fullWidth)
    (win : 0<play (round (top fullWidth-threshold) (top fullWidth-1) (play initial pre)) post) :
    post=[] ∧ OnTime start (pre.map Move.action) last ∧ threshold≤play initial pre := by
  have p := play_le pre initial (fun m hm => strict m (List.mem_append_left _ hm))
  have hs : ∀ m∈post,m.left<m.right := fun m hm => strict m (List.mem_append_right _ hm)
  rw [terminal_gate hw size (Nat.le_trans p fit)] at win
  have needed : threshold ≤ play initial pre := by
    by_cases h : threshold ≤ play initial pre
    · exact h
    · rw [if_neg h] at win; have hh := play_le post 0 hs; omega
  rw [if_pos needed] at win
  have noPost : post=[] := by
    cases post with
    | nil => rfl
    | cons a as =>
      simp only [play,kills_small (hs _ (.head _)) (Nat.le_refl 1)] at win
      have h := play_le as 0 (fun m hm => hs m (.tail _ hm)); omega
  have high : threshold/2^d ≤ play initial pre/2^d :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_trans (Nat.div_mul_le_self _ _) needed)
  rw [th,play_high w d initial pre imp,init] at high
  exact ⟨noPost,(clock_rigidity chain _ valid perm high).1,needed⟩

/-- A tight update carries both the reference and its predecessor. Thus every
strict deficit survives, irrespective of how far below reference the score fell. -/
theorem deficit_survives {p q x a b : Nat} (old : 0<a) (new : 0<b)
    (pred : round p q (a-1)=b-1) (miss : x<a) : round p q x<b := by
  have h := round_mono p q (x:=x) (y:=a-1) (by omega)
  omega

end UnaryGarden.Finish
