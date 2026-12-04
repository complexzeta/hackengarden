import UnaryCompiledRounds

namespace UnaryGarden.Compiler
open XorBounds Cover Words

def adminLow (f : Input) (i : Nat) (b attack : Bool) :=
  if allQ f i then (if attack then (if b then 4 else 0) else 4*sign f i b)
  else 4*sign f i (!attack)

theorem adminLow_fit (f : Input) (i : Nat) (b attack : Bool) : adminLow f i b attack<2^(lowWidth f) := by
  have base : 4<2^(lowWidth f) := by
    unfold lowWidth dataWidth; simp only [Nat.pow_add]; have := Nat.two_pow_pos (rows f).length; omega
  cases h : allQ f i <;> cases b <;> cases attack <;> simp [adminLow,h] <;>
    first | exact low_fit f (s:=sign f i _) (r:=0) (word_fit _ _ _) (by decide) | omega

theorem admin_step (f : Input) {i k y : Nat} (hi : i<n f) (idx : k/3=i) (adm : k%3≠1)
    (hy : y<2^(lowWidth f)) (a b : Bool) :
    update f (.var i a) (.var i b) (block (lowWidth f) (stage f k) y) =
    block (lowWidth f) (stage f k) (round (adminLow f i a true) (adminLow f i b false) y) := by
  have fit : i<2^(idWidth f) := Nat.lt_trans hi Nat.lt_log2_self
  have dis : stage f k &&& Guards.variableMask (idWidth f) i=0 := by
    unfold stage; rw [idx]; exact (Guards.fits_variable fit fit).2 ⟨rfl,by simp [adm]⟩
  exact guard_round (adminLow_fit _ _ _ _) (adminLow_fit _ _ _ _) hy dis

theorem ex_step (f : Input) {i k r : Nat} (hi : i<n f) (idx : k/3=i) (adm : k%3≠1)
    (ex : allQ f i=false) (hr : r<4) :
    update f (.var i false) (.var i false) (score f k (sign f i true) r) = score f k (sign f i false) r := by
  unfold score; rw [admin_step f hi idx adm (low_fit f (word_fit _ _ _) hr)]
  simp [adminLow,ex,Variable.existential_update (Words.signs_disjoint (rows f) i) hr,sign]

theorem univ_start (f : Input) {i : Nat} (b : Bool) (un : allQ f i=true) :
    startData f i=sign f i b ||| sign f i (!b) := by cases b <;> simp [startData,un,Nat.or_comm]

theorem dis_sign (f : Input) (i : Nat) (b : Bool) : sign f i b &&& sign f i (!b)=0 := by
  cases b <;> simpa [sign,Nat.and_comm] using Words.signs_disjoint (rows f) i

theorem dis_mark (f : Input) (i : Nat) (b : Bool) : sign f i b &&& 1=0 := by
  change word (rows f) (i,b) &&& (2^1-1)=0
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact even_word _ _

theorem univ_steps (f : Input) {i k r : Nat} (hi : i<n f) (idx : k/3=i) (adm : k%3≠1)
    (un : allQ f i=true) (hr : r<4) (b : Bool) :
    update f (.var i false) (.var i b) (score f k (startData f i) r)=score f k (sign f i (!b)) r ∧
    update f (.var i true) (.var i (!b)) (score f k (sign f i (!b)) r)=score f k 1 r ∧
    update f (.var i true) (.var i b) (score f k (startData f i) r)=score f k (sign f i (!b) ||| 1) r ∧
    update f (.var i false) (.var i (!b)) (score f k (sign f i (!b) ||| 1) r)=score f k 1 r := by
  have h := Variable.universal_updates (e:=1) (dis_sign f i b) (dis_mark f i b) (dis_mark f i (!b)) hr
  have one : 1<2^(dataWidth f) := by unfold dataWidth; rw [Nat.pow_add]; have := Nat.two_pow_pos (rows f).length; omega
  have extra := Nat.or_lt_two_pow (word_fit f i (!b)) one
  unfold score
  rw [admin_step f hi idx adm (low_fit f (start_fit f i) hr),admin_step f hi idx adm (low_fit f (word_fit f i (!b)) hr),
    admin_step f hi idx adm (low_fit f (start_fit f i) hr),admin_step f hi idx adm (low_fit f extra hr)]
  simp only [adminLow,un,if_true,if_false,Bool.false_eq_true,univ_start f b un]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp [h₁,h₂,h₃,h₄]

theorem cl_mem (f : Input) {j : Nat} (hj : j<f.cs.length) : cl f j∈matrix f :=
  .tail _ (by change cl f j∈f.cs; rw [cl,List.getElem?_eq_getElem hj]; exact List.getElem_mem hj)

theorem read_step (f : Input) {i j s : Nat} (hs : s<2^(dataWidth f)) :
    update f (.clause j) (.clause j) (score f (3*i+1) s 2)=
    block (lowWidth f) (stage f (3*i+1)) (round (4*mask f j) (4*mask f j+1) (4*s+2)) := by
  have dis : stage f (3*i+1) &&& 2=0 := (Guards.fits_clause _ _ _ _).2 (by simp)
  exact guard_round (low_fit f (r:=0) (mask_fit f j) (by decide))
    (low_fit f (r:=1) (mask_fit f j) (by decide)) (low_fit f hs (by decide)) dis

theorem read_sign (f : Input) {i j : Nat} (hi : i<n f) (hj : j<f.cs.length) (b : Bool) :
    update f (.clause j) (.clause j) (score f (3*i+1) (sign f i b) 2)=score f (3*i+1) (sign f i b) 2 ↔
      InClause (cl f j) (i,b) := by
  rw [read_step f (word_fit f i b)]
  unfold score block
  rw [Nat.add_left_cancel_iff]
  exact Guards.clause_membership (matrix_short f) (matrix_shape f) hi (cl_mem f hj)

end UnaryGarden.Compiler
