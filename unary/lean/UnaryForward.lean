import UnarySchedule

namespace UnaryGarden.Compiler
open XorBounds Words GardenFormula SuitedGame

private theorem read_path (f : Input) {i : Nat} (hi : i<n f) (b : Bool)
    (js : List Nat) (good : ∀ j∈js,j<f.cs.length) (lp rp : List Card)
    (cont : RW f (lp++cls (residual f i b js)) (rp++cls (residual f i b js))
      (score f (3*i+2) (sign f i b) 2)) :
    RW f (.gate (3*i)::.gate (3*i+1)::lp++cls js)
         (.gate (3*i)::.gate (3*i+1)::rp++cls js) (score f (3*i) (sign f i b) 2) := by
  apply single_gate (within_gate f (k:=3*i) (by omega) (word_fit _ _ _) (by decide : 2<4))
  apply collect hi b js good (.gate (3*i+1)::lp) (.gate (3*i+1)::rp)
  exact single_gate (within_gate f (k:=3*i+1) (by omega) (word_fit _ _ _) (by decide : 2<4)) cont

private theorem ex_path (f : Input) {i k : Nat} (hi : i<n f) (ex : allQ f i=false) (chosen : Bool)
    (js : List Nat) (good : ∀ j∈js,j<f.cs.length)
    (cont : let rest := .gate (3*i+2)::deck f (i+1) k++cls (residual f i chosen js)
            RW f rest rest (score f (3*i+2) (endData f i) 2)) :
    RW f (deck f i (k+1)++cls js) (deck f i (k+1)++cls js) (score f (3*i) (startData f i) 2) := by
  let pad := .gate (3*i+2)::deck f (i+1) k
  have fr (cs : List Nat) : Fresh i (pad++cls cs) := fresh_gate (fresh_tail f i k cs)
  simp only [endData,ex,Bool.false_eq_true,if_false] at cont
  simp only [deck,variables,ex,startData,Bool.false_eq_true,if_false,List.cons_append,List.nil_append]
  cases chosen with
  | false =>
    have path := read_path f hi false js good pad pad cont
    have won := single_var (fresh_gate (fresh_gate (fr js)))
      (ex_step f hi (k:=3*i) (by omega) (by omega) ex (by decide : 2<4)) path
    apply wins_perm won <;> dsimp [pad] <;> card_perm
  | true =>
    have after := single_var (fr (residual f i true js))
      (ex_step f hi (k:=3*i+2) (by omega) (by omega) ex (by decide : 2<4)) cont
    have path := read_path f hi true js good (.var i false::pad) (.var i false::pad) after
    apply wins_perm path <;> dsimp [pad] <;> card_perm

private theorem all_path (f : Input) {i k : Nat} (hi : i<n f) (un : allQ f i=true)
    (js : List Nat) (good : ∀ j∈js,j<f.cs.length)
    (cont : ∀ b, let rest := .gate (3*i+2)::deck f (i+1) k++cls (residual f i b js)
                 RW f rest rest (score f (3*i+2) (endData f i) 2)) :
    RW f (deck f i (k+1)++cls js) (deck f i (k+1)++cls js) (score f (3*i) (startData f i) 2) := by
  let pad := .gate (3*i+2)::deck f (i+1) k
  let rest := .gate (3*i)::.gate (3*i+1)::pad++cls js
  have fresh : Fresh i rest := fresh_gate (fresh_gate (fresh_gate (fresh_tail f i k js)))
  have branch (b : Bool) : RW f (.var i true::rest) (.var i (!b)::rest)
      (update f (.var i false) (.var i b) (score f (3*i) (startData f i) 2)) := by
    rw [(univ_steps f hi (k:=3*i) (by omega) (by omega) un (by decide : 2<4) b).1]
    have fin := cont (!b)
    simp only [endData,un,if_true] at fin
    have after := single_var (fresh_gate (fresh_tail f i k (residual f i (!b) js)))
      (univ_steps f hi (k:=3*i+2) (by omega) (by omega) un (by decide : 2<4) b).2.1 fin
    have path := read_path f hi (!b) js good (.var i true::pad) (.var i (!b)::pad) after
    apply wins_perm path <;> dsimp [rest,pad] <;> card_perm
  have won := two_replies fresh branch
  simp only [deck,variables,un,if_true,List.cons_append,List.nil_append]
  apply wins_perm won <;> dsimp [rest,pad] <;> card_perm

/-- A winning quantified strategy supplies the actual attacks. All legal matched
replies to a universal card are accounted for before selecting the next attack. -/
theorem true_to_cards (f : Input) : Protocol.trueMatrix f.flags 0 f.cs →
    RW f (cards f) (cards f) (initial f) := by
  have aux (fs : List Bool) (i : Nat) (suffix : f.flags.drop i=fs)
      (len : i+fs.length=n f) (live : fs≠[]) (js : List Nat) (good : ∀ j∈js,j<f.cs.length)
      (truth : T f fs i js) :
      RW f (deck f i fs.length++cls js) (deck f i fs.length++cls js) (score f (3*i) (startData f i) 2) := by
    induction fs generalizing i js with
    | nil => contradiction
    | cons flag fs ih =>
      have hi : i<n f := by simp at len; omega
      have hflag : allQ f i=flag := by
        have e := congrArg (fun l : List Bool => l[0]?) suffix
        simpa [allQ,List.getElem?_drop] using congrArg (fun v => v.getD false) e
      have tail : f.flags.drop (i+1)=fs := by
        have a := congrArg (List.drop 1) suffix
        simpa [List.drop_drop] using a
      let branchTruth (b : Bool) := T f fs (i+1) (residual f i b js)
      have finish (b : Bool) (h : branchTruth b) :
          let rest := .gate (3*i+2)::deck f (i+1) fs.length++cls (residual f i b js)
          RW f rest rest (score f (3*i+2) (endData f i) 2) := by
        by_cases last : fs=[]
        · change T f fs (i+1) (residual f i b js) at h
          rw [last] at h len ⊢
          have none : residual f i b js=[] := by
            cases e : residual f i b js with
            | nil => rfl
            | cons j ts => exact False.elim (h j (e ▸ List.Mem.head _))
          have hn : i+1=n f := by simpa using len
          simp only [none,cls,deck,List.length_nil,List.map_nil,List.nil_append,List.cons_append]
          apply single_gate rfl
          apply Wins.done
          have st := final_gate f i hn _ (score_fit f (3*i+2) (end_fit f i) (by decide : 2<4))
          exact st.2 (by unfold threshold; rw [show count f-1=3*i+2 by unfold count; omega,show n f-1=i by omega]; exact Nat.le_refl _)
        · have nx : i+1<n f := by cases fs <;> simp_all <;> omega
          apply single_gate (connect_gate f i 2 nx (by decide))
          exact ih (i+1) tail (by simp at len; omega) last _ (fun j hj => good j (List.mem_filter.1 hj).1) h
      have next := (t_step f fs i js flag).1 truth
      cases flag with
      | false =>
        obtain ⟨b,h⟩ := next
        exact ex_path f hi hflag b js good (finish b h)
      | true => exact all_path f hi hflag js good (fun b => finish b (next b))
  intro h
  exact aux f.flags 0 (by simp) (by simp [n]) f.nonempty _ (fun _ => List.mem_range.1) ((t_root f).2 h)

theorem true_to_garden (f : Input) (h : Protocol.trueMatrix f.flags 0 f.cs) :
    NormalGarden.Win (garden f) ∧ NormalGarden.Win (GardenQBF.flip (garden f)) := by
  have eq := compiled_outcomes f
  exact ⟨eq.1.1 (true_to_cards f h),eq.2⟩

end UnaryGarden.Compiler
