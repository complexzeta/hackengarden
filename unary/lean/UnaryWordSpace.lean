import UnaryProgram

namespace UnaryGarden.Cost
open Compiler

/-- Bounds all arithmetic intermediates in the scalar expression interpreter,
including subexpressions in branches that are skipped. -/
def Leaves (g : Frame) (w : Nat) : Scalar→Prop
  | .bin _ a b => Leaves g w a ∧ Leaves g w b
  | .ite c a b => Leaves g w c ∧ Leaves g w a ∧ Leaves g w b
  | s => val g s<2^w

def AllWords (g : Frame) (w : Nat) (s : Scalar) : Prop :=
  val g s<2^w ∧ match s with
  | .bin _ a b => AllWords g w a ∧ AllWords g w b
  | .ite c a b => AllWords g w c ∧ AllWords g w a ∧ AllWords g w b
  | _ => True

theorem AllWords.bound {g w e} (h : AllWords g w e) : val g e<2^w := by cases e <;> exact h.1

private theorem up {w v x : Nat} (le : w≤v) (lt : x<2^w) : x<2^v :=
  Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le)

theorem AllWords.raise {g : Frame} {w v : Nat} {s : Scalar} (h : AllWords g w s) (le : w≤v) :
    AllWords g v s := by
  induction s <;> simp only [AllWords] at h ⊢
  all_goals refine ⟨up le h.1,?_⟩
  all_goals first | trivial | exact ⟨by solve_by_elim [And.left,And.right],by solve_by_elim [And.left,And.right]⟩ |
    exact ⟨by solve_by_elim [And.left,And.right],by solve_by_elim [And.left,And.right],by solve_by_elim [And.left,And.right]⟩

theorem expression_words (g : Frame) (w : Nat) (e : Scalar) (h : Leaves g w e) :
    AllWords g ((w+1)*e.nodes) e := by
  induction e with
  | num | flag | sign | mask | ident =>
    simp only [AllWords,Scalar.nodes,Nat.mul_one,true_and,and_true]
    exact up (Nat.le_succ w) h
  | bin op a b ia ib =>
    obtain ⟨ha,hb⟩ := h
    have pa := ia ha; have pb := ib hb
    let x := (w+1)*a.nodes; let y := (w+1)*b.nodes
    change AllWords g x a at pa; change AllWords g y b at pb
    have t : (w+1)*(.bin op a b : Scalar).nodes=x+y+(w+1) := by simp [Scalar.nodes,Nat.mul_add,x,y]
    rw [t]
    refine ⟨?_,pa.raise (by omega),pb.raise (by omega)⟩
    have va := pa.bound; have vb := pb.bound
    have ux := up (show x≤x+y by omega) va; have uy := up (show y≤x+y by omega) vb
    rw [val_bin]
    cases op with
    | sub => exact up (by omega : x≤x+y+(w+1)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) va)
    | mul =>
      have m := Nat.mul_lt_mul_of_pos_right va (Nat.two_pow_pos y)
      have n := Nat.mul_le_mul_left (val g a) (Nat.le_of_lt vb)
      exact up (by omega : x+y≤x+y+(w+1)) (by rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt n m)
    | xor => exact up (by omega : x+y≤x+y+(w+1)) (Nat.xor_lt_two_pow ux uy)
    | bor => exact up (by omega : x+y≤x+y+(w+1)) (Nat.or_lt_two_pow ux uy)
    | plus =>
      apply up (show x+y+1≤x+y+(w+1) by omega)
      change val g a+val g b<2^(x+y+1); rw [Nat.pow_succ]; omega
  | ite c a b ic ia ib =>
    obtain ⟨hc,ha,hb⟩ := h
    have t : (w+1)*(.ite c a b : Scalar).nodes=
        (w+1)*c.nodes+(w+1)*a.nodes+(w+1)*b.nodes+(w+1) := by simp [Scalar.nodes,Nat.mul_add]
    rw [t]
    let total := (w+1)*c.nodes+(w+1)*a.nodes+(w+1)*b.nodes+(w+1)
    have pc := (ic hc).raise (show _≤total by dsimp [total]; omega)
    have pa := (ia ha).raise (show _≤total by dsimp [total]; omega)
    have pb := (ib hb).raise (show _≤total by dsimp [total]; omega)
    refine ⟨?_,pc,pa,pb⟩
    change (if val g c=0 then b.run g else a.run g).value<2^total
    split <;> first | exact pb.bound | exact pa.bound

def fieldWidth (f : Compiler.Input) := Physical.field (labelWidth f) (depth f)
def leafWidth (f : Compiler.Input) := fieldWidth f+8

theorem leafWidth_bound (f : Compiler.Input) : leafWidth f≤128*(lim f+1) := by
  have h := room_bounds f
  obtain ⟨nv,mc,_,nr,_,id,_⟩ := h
  have cc : f.cs.length+1≤lim f := mc
  have rank := Nat.log2_le_self (count f)
  have label := Nat.log2_le_self (3*(count f+f.cs.length+1))
  unfold leafWidth fieldWidth Physical.field depth clockWidth lowWidth dataWidth labelWidth count at *; omega

private theorem num_bds (f : Compiler.Input) :
    let g := view f; let b := 2^(leafWidth f)
    g.lift<b ∧ g.label<b ∧ g.payload<b ∧ g.clock<b ∧ g.low<b ∧ g.data<b ∧ g.idPair<b ∧
    3*g.nv<b ∧ 8<b := by
  have ge : ∀ j,j≤fieldWidth f → 2^j<2^(leafWidth f) := by
    intro j le; exact Nat.pow_lt_pow_of_lt (by decide) (by unfold leafWidth; omega)
  have nB : 3*(count f+f.cs.length+1)<2^(labelWidth f) := Nat.lt_log2_self
  have base : labelWidth f≤fieldWidth f := by unfold fieldWidth Physical.field; omega
  have fw := ge _ base
  simp only [view_lift,view_label,view_payload,view_low,view_clock,view_data,view_pair,view_nv]
  have facts (j : Nat) (h : j≤fieldWidth f) := ge j h
  refine ⟨ge _ (Nat.le_refl _),fw,ge _ ?_,ge _ ?_,ge _ ?_,ge _ ?_,ge _ ?_,?_,?_⟩
  all_goals first | (unfold fieldWidth Physical.field depth clockWidth lowWidth at *; omega) |
    (unfold count at nB; omega) |
    (exact Nat.lt_of_lt_of_le (by decide : 8<2^4) (Nat.pow_le_pow_right (by decide) (by unfold leafWidth; omega)))

theorem physical_words (f : Compiler.Input) (side : Bool) (a : Compiler.Card) (va : Valid f a) :
    AllWords (view f) (128*(leafWidth f+1)) (physical (view f) side a) := by
  let w := leafWidth f
  obtain ⟨liftB,labB,payB,ckB,lowB,dataB,pairB,cntB,numB⟩ := num_bds f
  have suit := Nat.lt_trans (group_fit f a va) labB
  have ident (i : Nat) : val (view f) (.ident i)<2^w := Nat.lt_trans (Guards.width (idWidth f) i) pairB
  have sg (i : Nat) (b : Bool) : val (view f) (.sign i b)<2^w := by rw [val_sign]; exact Nat.lt_trans (word_fit f i b) dataB
  have ma (j : Nat) : val (view f) (.mask j)<2^w := by rw [val_mask]; exact Nat.lt_trans (mask_fit f j) dataB
  have fl (i : Nat) : val (view f) (.flag i)<2^w := by
    change ((Hackengarden.readCell f.flags i).value.getD false).toNat<2^w
    cases (Hackengarden.readCell f.flags i).value.getD false <;> dsimp [w] at * <;> omega
  have rank (k : Nat) : 3*(view f).nv-k<2^w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) cntB
  have tri (p : Bool) : (if p then 5 else 3)<2^w := by cases p <;> dsimp [w] at * <;> omega
  have nums : Leaves (view f) w 0 ∧ Leaves (view f) w 1 ∧ Leaves (view f) w 2 ∧ Leaves (view f) w 4 := by
    change 0<_ ∧ 1<_ ∧ 2<_ ∧ 4<_; dsimp [w]; omega
  have limSub {a b : Nat} (h : a<2^w) : a-b<2^w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) h
  have leaf : Leaves (view f) w (physical (view f) side a) := by
    let g := view f
    have sfit (k : Nat) : Leaves g w (st g k) := by
      exact ⟨⟨numB,⟨⟨pairB,rank k⟩,ident (k/3)⟩⟩,tri (k%3==1)⟩
    have sf (i : Nat) : Leaves g w (start i) := ⟨fl i,⟨sg i true,sg i false⟩,sg i true⟩
    have ef (i : Nat) : Leaves g w (finish i) := ⟨fl i,nums.2.1,sg i false⟩
    have scfit (k : Nat) (z : Scalar) (hz : Leaves g w z) : Leaves g w (sc g k z) :=
      ⟨⟨lowB,sfit k⟩,⟨⟨nums.2.2.2,hz⟩,nums.2.2.1⟩⟩
    have tag : Leaves g w (2*blk g.label (.num (group a)) (.num (g.label-1-group a))) :=
      ⟨nums.2.2.1,⟨⟨labB,suit⟩,limSub (limSub labB)⟩⟩
    have q₁ : Leaves g w (.num (g.payload-1)) := limSub payB
    have q₂ : Leaves g w (.num (g.payload-2)) := limSub payB
    have q₃ : Leaves g w (.num (g.data-1)) := limSub dataB
    have q₄ : Leaves g w (.num (g.clock-1)) := limSub ckB
    have pl : Leaves g w (payload g side a) := by
      cases a with
      | gate k =>
        by_cases last : k=3*g.nv-1
        · cases side
          · simpa only [payload,last,if_true,if_false,Bool.false_eq_true] using q₂
          · simp only [payload,last,if_true]
            exact ⟨q₁,scfit _ _ (ef _)⟩
        · have hi (l : Nat) : Leaves g w (.num (g.clock-1)-st g l) := ⟨q₄,sfit _⟩
          by_cases mod : k%3=2
          · cases side <;> simp only [payload,last,mod,if_true,if_false,Bool.false_eq_true]
            · exact ⟨⟨lowB,hi _⟩,⟨nums.2.2.2,⟨q₃,sf _⟩⟩⟩
            · exact ⟨⟨lowB,hi _⟩,⟨nums.2.2.2,⟨q₃,ef _⟩⟩⟩
          · cases side <;> simp only [payload,last,mod,if_true,if_false,Bool.false_eq_true] <;> exact ⟨⟨lowB,hi _⟩,nums.1⟩
      | var i b =>
        have idFit : Leaves g w (blk 8 (.bin .xor (.num (g.idPair-1)) (.ident i)) 4) :=
          ⟨⟨numB,⟨limSub pairB,ident i⟩⟩,nums.2.2.2⟩
        have wd (d : Bool) : Leaves g w (4* .sign i d) := ⟨nums.2.2.2,sg i d⟩
        cases side <;> simp only [payload,if_true,if_false,Bool.false_eq_true]
        · exact ⟨⟨lowB,idFit⟩,⟨fl i,wd _,wd _⟩⟩
        · exact ⟨⟨lowB,idFit⟩,⟨fl i,by cases b <;> first | exact nums.1 | exact nums.2.2.2,wd _⟩⟩
      | clause j =>
        cases side <;> exact ⟨⟨lowB,nums.2.2.1⟩,⟨⟨nums.2.2.2,ma j⟩,by first | exact nums.1 | exact nums.2.1⟩⟩
    exact ⟨liftB,⟨⟨nums.2.2.1,⟨⟨payB,tag⟩,pl⟩⟩,by cases side <;> first | exact nums.1 | exact nums.2.1⟩⟩
  exact (expression_words _ w _ leaf).raise (by
    simpa [Nat.mul_comm 128] using Nat.mul_le_mul_left (w+1) (expr_nodes (view f) side a))

end UnaryGarden.Cost
