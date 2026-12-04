import UnaryEmit

namespace UnaryGarden.Cost
open Compiler Cover Words Hackengarden XorBounds

def room (s : Nat) := 256*((s+1)*(s+1))
abbrev lim (f : Compiler.Input) := room (scale f)
abbrev view (f : Compiler.Input) := frame f (Compiler.rows f)

theorem room_bounds (f : Compiler.Input) :
    n f≤lim f ∧ (matrix f).length≤lim f ∧
    (requests (n f) (matrix f)).length≤lim f ∧ (Compiler.rows f).length≤lim f ∧
    (cards f).length≤lim f ∧ idWidth f≤lim f ∧ 0<lim f := by
  let s := scale f
  let v := n f
  let c := f.cs.length
  let m := (requests v (matrix f)).length
  have a : v≤s := by dsimp [v,s,scale]; omega
  have b : c≤s := by dsimp [c,s,scale]; omega
  have mEq : m=2*(v*(c+1)) := by simp only [m,request_count,matrix,List.length_cons,c,Nat.mul_left_comm]
  have prod := Nat.mul_le_mul (show v≤s+1 by omega) (show c+1≤s+1 by omega)
  have ss : s+1≤(s+1)*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
  have logm := Nat.log2_le_self m
  have logr := Nat.log2_le_self v
  have rEq : (Compiler.rows f).length=16*(m.log2+1) := (row_lengths _ _ _).1
  have dk := deck_length f 0 v
  have ce : (cards f).length=(deck f 0 v).length+c := by simp [cards,v,c]
  change v≤256*((s+1)*(s+1)) ∧ c+1≤_ ∧ m≤_ ∧ _ ∧ _ ∧ _ ∧ _
  change v≤256*((s+1)*(s+1)) ∧ c+1≤256*((s+1)*(s+1)) ∧ m≤256*((s+1)*(s+1)) ∧
    (Compiler.rows f).length≤256*((s+1)*(s+1)) ∧ (cards f).length≤256*((s+1)*(s+1)) ∧ v.log2+1≤256*((s+1)*(s+1)) ∧ 0<256*((s+1)*(s+1))
  omega

theorem view_fit (f : Compiler.Input) : Fits (view f) (lim f) := by
  obtain ⟨v,c,_,r,_,id,_⟩ := room_bounds f
  constructor
  · exact v
  · have cc : f.cs.length+1≤lim f := c; exact Nat.le_trans (Nat.le_succ _) cc
  · exact v
  · exact id
  · exact r
  · intro a ha; have eq := ((row_lengths _ _ _).2 a ha); exact Nat.le_trans (Nat.le_of_eq eq) v
  · intro a ha; exact Nat.le_trans (Nat.le_of_eq (f.shape a ha)) v

def val (g : Frame) (s : Scalar) := (s.run g).value
@[simp] theorem val_num (g : Frame) (v : Nat) : val g (.num v)=v := rfl
@[simp] theorem val_nat0 (g : Frame) : val g 0=0 := rfl
@[simp] theorem val_nat1 (g : Frame) : val g 1=1 := rfl
@[simp] theorem val_nat2 (g : Frame) : val g 2=2 := rfl
@[simp] theorem val_nat4 (g : Frame) : val g 4=4 := rfl
@[simp] theorem val_add (g : Frame) (a b : Scalar) : val g (a+b)=val g a+val g b := rfl
@[simp] theorem val_mul (g : Frame) (a b : Scalar) : val g (a*b)=val g a*val g b := rfl
@[simp] theorem val_sub (g : Frame) (a b : Scalar) : val g (a-b)=val g a-val g b := rfl
@[simp] theorem val_bin (g : Frame) (o : Op) (a b : Scalar) : val g (.bin o a b)=o.apply (val g a) (val g b) := rfl
@[simp] theorem val_id (g : Frame) (i : Nat) : val g (.ident i)=Guards.idWord g.iw i := rfl
@[simp] theorem val_blk (g : Frame) (base : Nat) (a b : Scalar) : val g (blk base a b)=base*val g a+val g b := rfl
@[simp] theorem val_flag_ite (f : Compiler.Input) (i : Nat) (a b : Scalar) :
    val (view f) (.ite (.flag i) a b)=if allQ f i then val (view f) a else val (view f) b := by
  change (if ((readCell f.flags i).value.getD false).toNat=0 then b.run (view f) else a.run (view f)).value=_
  rw [(read_cell _ _).1]; cases h : allQ f i <;> simp [allQ] at h <;> simp [allQ,h,val]

@[simp] theorem val_sign (f : Compiler.Input) (i : Nat) (b : Bool) : val (view f) (.sign i b)=Compiler.sign f i b :=
  (word_time _ (view_fit f) i b).1
@[simp] theorem val_mask (f : Compiler.Input) (j : Nat) : val (view f) (.mask j)=Compiler.mask f j := (mask_time _ (view_fit f) j).1

@[simp] theorem val_st (f : Compiler.Input) (k : Nat) : val (view f) (st (view f) k)=stage f k := by
  simp only [st,val_blk,val_id,val_num]; rfl
@[simp] theorem val_start (f : Compiler.Input) (i : Nat) : val (view f) (start i)=startData f i := by
  simp [start,startData,Op.apply]
@[simp] theorem val_finish (f : Compiler.Input) (i : Nat) : val (view f) (finish i)=endData f i := by
  simp [finish,endData]
@[simp] theorem val_sc (f : Compiler.Input) (k : Nat) (s : Scalar) :
    val (view f) (sc (view f) k s)=score f k (val (view f) s) 2 := by simp [sc]; rfl

@[simp] theorem view_nv (f : Compiler.Input) : (view f).nv=n f := rfl
@[simp] theorem view_iw (f : Compiler.Input) : (view f).iw=idWidth f := rfl
@[simp] theorem view_pair (f : Compiler.Input) : (view f).idPair=2^(2*idWidth f) := rfl
@[simp] theorem view_clock (f : Compiler.Input) : (view f).clock=2^(clockWidth f) := rfl
@[simp] theorem view_data (f : Compiler.Input) : (view f).data=2^(dataWidth f) := rfl
@[simp] theorem view_low (f : Compiler.Input) : (view f).low=2^(lowWidth f) := rfl
@[simp] theorem view_payload (f : Compiler.Input) : (view f).payload=2^(depth f) := rfl
@[simp] theorem view_lift (f : Compiler.Input) : (view f).lift=2^(Physical.field (labelWidth f) (depth f)) := rfl
@[simp] theorem view_label (f : Compiler.Input) : (view f).label=2^(labelWidth f) := rfl

theorem val_payload (f : Compiler.Input) (side : Bool) (a : Compiler.Card) :
    val (view f) (payload (view f) side a)=bound f side a := by
  cases a with
  | gate k =>
    by_cases last : k=3*n f-1 <;> by_cases mod : k%3=2 <;> cases side <;>
      simp only [payload,bound,gateLow,threshold,count,view_nv,last,mod,if_true,if_false,Bool.false_eq_true,
        val_sub,val_sc,val_finish,val_start,val_blk,val_st,val_mul,val_num,val_nat4,val_nat0,
        view_payload,view_low,view_clock,view_data,block,top] <;> omega
  | var i b =>
    cases side <;> cases b <;> cases q : allQ f i <;>
      simp only [payload,bound,q,val_blk,val_flag_ite,val_mul,val_nat4,val_nat0,val_bin,val_num,val_id,val_sign,
        Op.apply,Guards.variableMask,block,top,view_pair,view_iw,view_low,if_true,if_false,Bool.false_eq_true]
  | clause j =>
    cases side <;> simp only [payload,bound,val_blk,val_nat2,val_nat4,val_nat1,val_nat0,val_add,val_mul,val_mask,
      view_low,block,if_true,if_false,Bool.false_eq_true]

def sideBound (f : Compiler.Input) (side : Bool) (a : Compiler.Card) :=
  2^(Physical.field (labelWidth f) (depth f))+
    (2*Tags.mask (labelWidth f) (Cert.pack (depth f) (card f side a))+(if side then 0 else 1))

theorem val_physical (f : Compiler.Input) (side : Bool) (a : Compiler.Card) :
    val (view f) (physical (view f) side a)=sideBound f side a := by
  have eq := Nat.mod_eq_of_lt (bound_fit f a side)
  simp only [physical,sideBound,card,Tags.mask,Tags.code,Tags.word,Cert.pack,block,top,eq,
    val_add,val_mul,val_blk,val_num,val_nat2,val_payload,view_lift,view_label,view_payload]
  cases side <;> rfl

def drawT (f : Compiler.Input) (g : Frame) : Work NormalGarden.Position :=
  let as := cards f
  let red := visitMap (fun a => (physical g true a).run g) as
  let blue := visitMap (fun a => (physical g false a).run g) as
  let seed := (2*sc g 0 (start 0)).run g
  ⟨⟨seed.value::red.value,0::blue.value,[]⟩,
    red.ticks+blue.ticks+seed.ticks+32*(g.nv+1)*(g.nv+g.nc+1)+256*(g.nv+g.nc+g.rs.length+1)⟩

def drawBudget (N : Nat) := 2*(1+N*(128*unitBudget N+3))+128*unitBudget N+
  32*(N+1)*(N+N+1)+256*(N+N+N+1)

theorem draw_time (f : Compiler.Input) : (drawT f (view f)).value=garden f ∧
    (drawT f (view f)).ticks≤drawBudget (lim f) := by
  let g := view f; let N := lim f
  have h : Fits g N := view_fit f
  have cards : (Compiler.cards f).length≤N := (room_bounds f).2.2.2.2.1
  have emit (side : Bool) := visit_map (Compiler.cards f) (fun a => (physical g side a).run g) (c:=128*unitBudget N)
    (fun a _ => Nat.le_trans (scalar_time g h _) (Nat.mul_le_mul_right _ (expr_nodes g side a)))
  have seed := scalar_time g h (2*sc g 0 (start 0))
  have e : (2*sc g 0 (start 0)).nodes≤128 := by apply of_decide_eq_true; rfl
  have seedCap := Nat.mul_le_mul_right (unitBudget N) e
  constructor
  · have out (side : Bool) : (visitMap (fun a => (physical g side a).run g) (Compiler.cards f)).value=
        (Compiler.cards f).map (sideBound f side) := by
      rw [(emit side).1]; exact List.map_congr_left (fun a _ => val_physical f side a)
    have se : val g (2*sc g 0 (start 0))=2*initial f := by simp [g,initial]
    change NormalGarden.Position.mk (val g (2*sc g 0 (start 0))::_) (0::_) []=_
    rw [se,out true,out false]
    unfold Compiler.garden Cert.draw Physical.garden
    simp [BareWrapper.liftHand,Physical.redBase,Physical.blueBase,hand,sideBound,List.map_map,Function.comp_def]
  · have a := (emit true).2; have b := (emit false).2
    have caps := Nat.mul_le_mul_right (128*unitBudget N+3) cards
    have nv := h.width; have nc : g.nc≤N := h.clauses; have nr := h.count
    have dk := Nat.mul_le_mul (show 32*(g.nv+1)≤32*(N+1) by omega) (show g.nv+g.nc+1≤N+N+1 by omega)
    change (drawT f g).ticks≤drawBudget N
    dsimp only [drawT,drawBudget]
    omega

end UnaryGarden.Cost
