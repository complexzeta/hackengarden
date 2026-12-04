import UnarySegments

namespace UnaryGarden.Compiler
open XorBounds Words

/-- The Boolean value used to interpret a completed read interval. -/
def value (f : Input) (u : Nat→Bool) (i : Nat) (pre : List Bool) :=
  if allQ f i then u i else pre.isEmpty

def properRead (f : Input) (i s : Nat) (b : Bool) :=
  ∀ j,j<f.cs.length →
    update f (.clause j) (.clause j) (score f (3*i+1) s 2)=score f (3*i+1) s 2 →
      InClause (cl f j) (i,b)

theorem read_subset (f : Input) {i j s : Nat} (hs : s<2^(dataWidth f))
    (h : update f (.clause j) (.clause j) (score f (3*i+1) s 2)=score f (3*i+1) s 2) :
    s &&& allowed (n f) (rows f) (cl f j)=s := by
  rw [read_step f hs] at h
  unfold score block at h
  apply (Guards.complement_disjoint hs).1
  exact (clause_test _ _).1 (Nat.add_left_cancel h)

theorem proper_literal (f : Input) {i : Nat} (hi : i<n f) (b : Bool) : properRead f i (sign f i b) b :=
  fun _ hj h => (read_sign f hi hj b).1 h

theorem proper_both (f : Input) {i : Nat} (hi : i<n f) (un : allQ f i=true) (b : Bool) :
    properRead f i (startData f i) b := by
  intro j hj h
  have sub := read_subset f (start_fit f i) h
  simp only [startData,un,if_true] at sub
  exact False.elim (Variable.both_signs_fail (matrix_short f) (matrix_shape f) hi (cl_mem f hj) sub)

theorem proper_odd (f : Input) {i s : Nat} (hs : s<2^(dataWidth f)) (odd : s%2=1) (b : Bool) :
    properRead f i s b := fun _ _ h => False.elim (Variable.marker_fails _ _ _ _ odd (read_subset f hs h))

theorem one_fit (f : Input) : 1<2^(dataWidth f) := by
  unfold dataWidth; rw [Nat.pow_add]; have := Nat.two_pow_pos (rows f).length; omega

theorem marked_odd (s : Nat) : (s ||| 1)%2=1 := by
  change (s ||| 1)%2^1=1
  rw [Nat.or_mod_two_pow]
  rcases (show s%2^1=0 ∨ s%2^1=1 by omega) with h|h <;> rw [h] <;> decide

private theorem one_split {pre post : List Bool} (h : (pre++post).Perm [false]) :
    (pre=[] ∧ post=[false]) ∨ (pre=[false] ∧ post=[]) := by
  have len := h.length_eq
  cases pre with
  | nil => simpa using (List.perm_singleton.mp h)
  | cons a pre =>
    have e : pre=[] ∧ post=[] := by simp only [List.length_append,List.length_cons,List.length_nil] at len; simp only [← List.length_eq_zero_iff]; omega
    obtain ⟨rfl,rfl⟩ := e
    simp_all

private theorem two_split {pre post : List Bool} (h : (pre++post).Perm [false,true]) :
    ∃ a, (pre=[] ∧ post=[a,!a]) ∨ (pre=[a] ∧ post=[!a]) ∨ (pre=[a,!a] ∧ post=[]) := by
  have len := h.length_eq
  have pair {a b : Bool} (p : [a,b].Perm [false,true]) : b= !a := by
    have f := p.mem_iff.2 (by simp : false∈[false,true])
    have t := p.mem_iff.2 (by simp : true∈[false,true])
    cases a <;> cases b <;> simp_all
  cases pre with
  | nil =>
    match post with
    | [a,b] => exact ⟨a,Or.inl ⟨rfl,by rw [pair h]⟩⟩
    | [] | [_] | _::_::_::_ => simp at len
  | cons a pre =>
    cases pre with
    | nil =>
      match post with
      | [b] => exact ⟨a,Or.inr (Or.inl ⟨rfl,by rw [pair h]⟩)⟩
      | [] | _::_::_ => simp at len
    | cons b pre =>
      have e : pre=[] ∧ post=[] := by simp only [List.length_append,List.length_cons,List.length_nil] at len; simp only [← List.length_eq_zero_iff]; omega
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨a,Or.inr (Or.inr ⟨by rw [pair h],rfl⟩)⟩

/-- The administrative cards spent on either side of the read stage determine
one reference word. Both administrative transitions also preserve the reserve digit. -/
theorem local_data (f : Input) (u : Nat→Bool) {i pre post} (hi : i<n f)
    (inv : (pre++post).Perm (stock f i)) :
    ∃ s, s<2^(dataWidth f) ∧ properRead f i s (value f u i pre) ∧
      ∀ r,r<4 →
        run f u (score f (3*i) (startData f i) r) (vars i pre)=score f (3*i) s r ∧
        run f u (score f (3*i+2) s r) (vars i post)=score f (3*i+2) (endData f i) r := by
  cases q : allQ f i with
  | false =>
    simp only [stock,q,Bool.false_eq_true,if_false] at inv
    rcases one_split inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨_,word_fit f i true,by simpa [value,q] using proper_literal f hi true,?_⟩
      intro r hr
      simp only [vars,List.map_cons,List.map_nil,run,startData,endData,q,reply,if_false,Bool.false_eq_true,true_and,and_true]
      exact ex_step f hi (k:=3*i+2) (r:=r) (by omega) (by omega) q hr
    · refine ⟨_,word_fit f i false,by simpa [value,q] using proper_literal f hi false,?_⟩
      intro r hr
      simp only [vars,List.map_cons,List.map_nil,run,startData,endData,q,reply,if_false,Bool.false_eq_true,true_and,and_true]
      exact ex_step f hi (k:=3*i) (r:=r) (by omega) (by omega) q hr
  | true =>
    simp only [stock,q,if_true] at inv
    obtain ⟨a,h⟩ := two_split inv
    have data (k : Nat) (idx : k/3=i) (adm : k%3≠1) (r : Nat) (hr : r<4) :=
      And.intro (univ_steps f hi idx adm q hr (u i)) (univ_steps f hi idx adm q hr (!(u i)))
    have marked := Nat.or_lt_two_pow (word_fit f i (!(u i))) (one_fit f)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨_,start_fit f i,proper_both f hi q _,?_⟩
      intro r hr
      obtain ⟨⟨_,_,a₁,a₂⟩,⟨b₁,b₂,_,_⟩⟩ := data (3*i+2) (by omega) (by omega) r hr
      cases a <;> simp_all [vars,run,reply,endData]
    · cases a with
      | false =>
        refine ⟨_,word_fit f i (u i),?_,?_⟩
        · simpa [value,q] using proper_literal f hi (u i)
        intro r hr
        have h₁ := (data (3*i) (by omega) (by omega) r hr).2.1
        have h₂ := (data (3*i+2) (by omega) (by omega) r hr).2.2.1
        simp_all [vars,run,reply,endData]
      | true =>
        refine ⟨_,marked,proper_odd f marked (marked_odd _) _,?_⟩
        intro r hr
        have h₁ := (data (3*i) (by omega) (by omega) r hr).1.2.2.1
        have h₂ := (data (3*i+2) (by omega) (by omega) r hr).1.2.2.2
        simp_all [vars,run,reply,endData]
    · refine ⟨1,one_fit f,proper_odd f (one_fit f) rfl _,?_⟩
      intro r hr
      obtain ⟨⟨_,_,a₁,a₂⟩,⟨b₁,b₂,_,_⟩⟩ := data (3*i) (by omega) (by omega) r hr
      cases a <;> simp_all [vars,run,reply,endData]

end UnaryGarden.Compiler
