import UnaryRounds

/-! A trace may interleave an arbitrary number of guard rounds among the gates.
The certificate OnTime records the actual high score throughout such a trace. -/
namespace UnaryGarden.Clock
open XorBounds

inductive Action where
  | guard (bound : Nat)
  | gate (source target : Nat)
deriving DecidableEq, Repr

def step (w : Nat) : Action → Nat → Nat
  | .guard a => round a a
  | .gate s t => UnaryGarden.gate w s t

def Valid (w : Nat) : Action → Prop
  | .guard _ => True
  | .gate s t => t < s ∧ s ≤ top w

def AllValid (w : Nat) (as : List Action) := ∀ a∈as, Valid w a

def run (w : Nat) (x : Nat) : List Action → Nat
  | [] => x
  | a::as => run w (step w a x) as

theorem run_append (w x : Nat) (as bs : List Action) :
    run w x (as++bs)=run w (run w x as) bs := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => exact ih (step w a x)

private theorem step_le {w : Nat} {a : Action} (h : Valid w a) (x : Nat) :
    step w a x ≤ x := by
  cases a with
  | guard b => exact matching_reply _ _ _ (Nat.le_refl _)
  | gate s t =>
    obtain ⟨hlt,hs⟩ := h
    exact matching_reply _ _ _ (show top w-s ≤ top w-t by omega)

theorem run_le {w : Nat} {as : List Action} (h : AllValid w as) (x : Nat) :
    run w x as ≤ x := by
  induction as generalizing x with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    exact Nat.le_trans (ih (fun z hz => h z (.tail _ hz)) _) (step_le (h a (.head _)) _)

/-- The gates left after forgetting all guard rounds, in actual play order. -/
def gates : List Action → List (Nat × Nat)
  | [] => []
  | .guard _::as => gates as
  | .gate s t::as => (s,t)::gates as

theorem gates_append (as bs : List Action) : gates (as++bs) = gates as ++ gates bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [gates,ih]

private theorem split_gate {as : List Action} (h : (s,t)∈gates as) :
    ∃ l r, as=l++(.gate s t)::r := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    cases a with
    | guard b =>
      obtain ⟨l,r,he⟩ := ih h
      exact ⟨.guard b::l,r,by simp [he]⟩
    | gate b c =>
      rcases List.mem_cons.mp h with he|h'
      · cases he; exact ⟨[],as,rfl⟩
      · obtain ⟨l,r,he⟩ := ih h'
        exact ⟨.gate b c::l,r,by simp [he]⟩

inductive OnTime : Nat → List Action → Nat → Prop
  | nil (s) : OnTime s [] s
  | guard {s t a as} : s &&& a = 0 → OnTime s as t → OnTime s (.guard a::as) t
  | gate {s t u as} : OnTime t as u → OnTime s (.gate s t::as) u

theorem OnTime.append (h : OnTime s as t) (g : OnTime t bs u) : OnTime s (as++bs) u := by
  induction h with
  | nil => exact g
  | guard hd _ ih => exact .guard hd (ih g)
  | gate _ ih => exact .gate (ih g)

/-- Once an odd ceiling has been reached, retaining it permits only guards
disjoint from the ceiling. This also proves that an initial deficit persists. -/
theorem holds_ceiling {w t x : Nat} {as : List Action} (h : AllValid w as)
    (odd : t%2=1) (cap : x ≤ t) (win : t ≤ run w x as) :
    x=t ∧ gates as=[] ∧ OnTime t as t := by
  have upper := run_le h x
  have eq : x=t := by omega
  subst x
  refine ⟨rfl,?_⟩
  induction as with
  | nil => exact ⟨rfl,.nil _⟩
  | cons a as ih =>
    have va := h a (.head _)
    have vs : AllValid w as := fun z hz => h z (.tail _ hz)
    have next := run_le vs (step w a t)
    have le := step_le va t
    change t ≤ run w (step w a t) as at win
    have same : step w a t = t := by omega
    rw [same] at win
    have upper' := run_le vs t
    cases a with
    | guard b =>
      have eq' : round b b t = t := same
      have hd : t &&& b = 0 := by rw [← eq']; exact lower_disjoint _ _
      have tail := ih vs win upper'
      exact ⟨tail.1,.guard hd tail.2⟩
    | gate s v =>
      obtain ⟨lt,hs⟩ := va
      have drop := strict_on_odd (p:=top w-s) (q:=top w-v) (by omega) odd
      change round (top w-s) (top w-v) t = t at same
      omega

/-- A prescribed chain starts at an odd stage and appends strict gates with odd targets. -/
inductive Chain (w : Nat) : Nat → List (Nat × Nat) → Nat → Prop
  | start {s} : s ≤ top w → s%2=1 → Chain w s [] s
  | extend {s m t gs} : Chain w s gs m → t<m → t%2=1 → Chain w s (gs++[(m,t)]) t

theorem Chain.bounds (h : Chain w s gs t) : s ≤ top w ∧ t ≤ s := by
  induction h with
  | start hs _ => exact ⟨hs,Nat.le_refl _⟩
  | extend _ _ _ ih => omega

/-- Permitting any permutation and any guards, a successful trace must use every
gate at its prescribed source and every guard at a stage it fixes. -/
theorem clock_rigidity {w s t : Nat} {order : List (Nat × Nat)} (chain : Chain w s order t)
    (as : List Action) (valid : AllValid w as) (perm : (gates as).Perm order)
    (survive : t ≤ run w s as) : OnTime s as t ∧ run w s as=t := by
  induction chain generalizing as with
  | start hs odd =>
    have hh := holds_ceiling valid odd (Nat.le_refl _) survive
    exact ⟨hh.2.2,Nat.le_antisymm (run_le valid _) survive⟩
  | @extend m t gs prev lt odd ih =>
    have mem : (m,t) ∈ gates as := perm.mem_iff.2 (by simp)
    obtain ⟨l,r,rfl⟩ := split_gate mem
    have vl : AllValid w l := fun a ha => valid a (List.mem_append_left _ ha)
    have vr : AllValid w r := fun a ha => valid a (List.mem_append_right _ (.tail _ ha))
    have bs := prev.bounds
    have small := run_le vl s
    have cap := gate_cap (w:=w) (s:=m) (x:=run w s l) (t:=t) (by omega) (by omega)
    rw [run_append] at survive
    change t ≤ run w (UnaryGarden.gate w m t (run w s l)) r at survive
    have tail := holds_ceiling vr odd cap survive
    have need : m ≤ run w s l := by
      apply Nat.le_of_not_lt
      intro h
      have deficit := gate_deficit (w:=w) (x:=run w s l) (s:=m) (t:=t) (by omega) (by omega) odd (by omega)
      omega
    rw [gates_append] at perm
    simp only [gates,tail.2.1] at perm
    have lp : (gates l).Perm gs := (List.perm_append_right_iff _).1 perm
    have head := ih l vl lp need
    refine ⟨head.1.append (.gate tail.2.2),?_⟩
    rw [run_append]
    change run w (UnaryGarden.gate w m t (run w s l)) r = t
    rw [tail.1] at survive ⊢
    exact Nat.le_antisymm (run_le vr t) survive

end UnaryGarden.Clock
