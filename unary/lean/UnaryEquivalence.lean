import UnaryTraceSound
import UnaryForward

namespace UnaryGarden.Compiler
open Words

def SamePast (f : Input) (u v : Nat→Bool) (i : Nat) :=
  ∀ j,j<i → allQ f j=true → u j=v j

theorem causal {f : Input} {u v : Nat→Bool} {i : Nat} (_ex : allQ f i=false)
    (past : SamePast f u v i) (t : Strategy) {k fin : Nat} (before : k≤3*i)
    (order : Ordered f k (history f u t) fin) :
    decVar i (history f u t) false=decVar i (history f v t) false := by
  induction t generalizing k with
  | endGame => rfl
  | attack a next ih =>
    cases a with
    | gate j =>
      simp only [history,reply,decVar]
      by_cases stop : j=3*i
      · simp [stop]
      · simp only [if_neg stop]
        cases order with
        | gate rest => exact ih _ (by omega) rest
    | clause j =>
      cases order with
      | clause _ rest => exact ih _ before rest
    | var j b =>
      simp only [history,decVar]
      by_cases stop : j=i
      · simp [stop]
      · simp only [if_neg stop]
        cases order with
        | var eq _ rest =>
          have same : reply f u (.var j b)=reply f v (.var j b) := by
            cases q : allQ f j
            · simp [reply,q]
            · simp [reply,q,past j (by omega) q]
          rw [←same]
          exact ih _ before rest

def realization (f : Input) (t : Strategy) (u : Nat→Bool) := assigned f u (history f u t)

theorem quantified_of_online (f : Input) (s : (Nat→Bool)→Nat→Bool)
    (un : ∀ u i,allQ f i=true → s u i=u i)
    (online : ∀ u v i,allQ f i=false → SamePast f u v i → s u i=s v i)
    (satisfies : ∀ u j,j<f.cs.length → ∃ k,k<n f ∧ InClause (cl f j) (k,s u k)) :
    Protocol.trueMatrix f.flags 0 f.cs := by
  let live (u : Nat→Bool) (i : Nat) (js : List Nat) :=
    ∀ v,SamePast f v u i → ∀ j∈js,∃ k,i≤k ∧ k<n f ∧ InClause (cl f j) (k,s v k)
  have step (fs : List Bool) (i : Nat) (tail : f.flags.drop i=fs) (len : i+fs.length=n f)
      (u : Nat→Bool) (js : List Nat) (h : live u i js) : T f fs i js := by
    induction fs generalizing i u js with
    | nil =>
      intro j hj
      obtain ⟨k,ge,lt,_⟩ := h u (fun _ _ _ => rfl) j hj
      simp only [List.length_nil,Nat.add_zero] at len
      omega
    | cons flag fs ih =>
      have atI : allQ f i=flag := by
        have a := congrArg (fun l : List Bool => l[0]?) tail
        simpa [allQ,List.getElem?_drop] using congrArg (fun v => v.getD false) a
      have rest : f.flags.drop (i+1)=fs := by
        have a := congrArg (List.drop 1) tail
        simpa [List.drop_drop] using a
      have branch (b : Bool) (w : Nat→Bool) (old : SamePast f w u i)
          (set : ∀ v,SamePast f v w (i+1) → s v i=b) :
          T f fs (i+1) (residual f i b js) := by
        apply ih (i+1) rest (by simp only [List.length_cons] at len; omega) w
        intro v past j hj
        obtain ⟨mem,miss⟩ := List.mem_filter.1 hj
        have past' : SamePast f v u i := fun k lt q => (past k (by omega) q).trans (old k lt q)
        obtain ⟨k,ge,lt,hit⟩ := h v past' j mem
        refine ⟨k,?_,lt,hit⟩
        by_cases eq : k=i
        · subst k; rw [set v past] at hit
          simp [InClause] at hit
          simp [hit] at miss
        · omega
      apply (t_step f fs i js flag).2
      cases flag with
      | false =>
        refine ⟨s u i,branch (s u i) u (fun _ _ _ => rfl) ?_⟩
        exact fun v past => online v u i atI (fun j lt q => past j (by omega) q)
      | true =>
        intro b; let w := fun j => if j=i then b else u j
        refine branch b w ?_ ?_
        · intro j lt _; simp [w,show j≠i by omega]
        · intro v past; rw [un v i atI,past i (by omega) atI]; simp [w]
  apply (t_root f).1
  exact step f.flags 0 (by simp) (by simp [n]) (fun _ => false) _ (by
    intro v _ j hj; obtain ⟨k,lt,hit⟩ := satisfies v j (List.mem_range.1 hj)
    exact ⟨k,Nat.zero_le _,lt,hit⟩)

theorem cards_to_true (f : Input) (win : RW f (cards f) (cards f) (initial f)) :
    Protocol.trueMatrix f.flags 0 f.cs := by
  obtain ⟨t,exec⟩ := extract win
  have play (u : Nat→Bool) := strategy_run u exec (reply_perm f u)
  apply quantified_of_online f (realization f t)
  · intro u i h; simp [realization,assigned,h]
  · intro u v i h past
    simp only [realization,assigned,h,if_false,Bool.false_eq_true]
    exact causal h past t (Nat.zero_le _) (successful_order f u (play u).1 (play u).2)
  · intro u j hj
    have h := successful_evidence f u (play u).1 (play u).2
    have mem := (play u).1.mem_iff.2 ((valid_iff f (.clause j)).2 hj)
    obtain ⟨k,_,lt,hit⟩ := h j mem
    exact ⟨k,lt,hit⟩

/-- For every normalized quantified input, its garden is N when the input
is true and R when it is false. Win names the player to move. -/
theorem outcome_equivalence (f : Input) :
    (NormalGarden.Win (garden f) ↔ Protocol.trueMatrix f.flags 0 f.cs) ∧
      NormalGarden.Win (GardenQBF.flip (garden f)) := by
  obtain ⟨left,right⟩ := compiled_outcomes f
  exact ⟨left.symm.trans ⟨cards_to_true f,true_to_cards f⟩,right⟩

end UnaryGarden.Compiler
