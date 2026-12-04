import UnaryCoverTime

namespace UnaryGarden.Cost
open Compiler Cover Words Hackengarden XorBounds

/-- Cached scalar dimensions. The separating family is computed once and passed
to the renderer. Base fields store powers of two so packing uses ordinary
multiplication and addition. -/
structure Frame where
  fs : List Bool
  cs : List Request
  rs : List Row
  nv : Nat
  nc : Nat
  iw : Nat
  label : Nat
  payload : Nat
  low : Nat
  data : Nat
  clock : Nat
  idPair : Nat
  lift : Nat

def frame (f : Compiler.Input) (rs : List Row) : Frame :=
  let v := f.flags.length
  let c := f.cs.length
  let i := v.log2+1
  let w := (3*(3*v+c+1)).log2+1
  let a := rs.length+2
  let l := a+2
  let h := ((3*v).log2+1)+2*i+3
  let d := h+l
  ⟨f.flags,f.cs,rs,v,c,i,2^w,2^d,2^l,2^a,2^h,2^(2*i),2^(Physical.field w d)⟩

def digitsT (i : Nat) (b : Bool) : List Row → Work Nat
  | [] => ⟨b.toNat,2⟩
  | r::rs => let t := readCell r i; let z := digitsT i b rs
             ⟨2*z.value+(t.value.getD false == b).toNat,t.ticks+z.ticks+7⟩

theorem digits_time {N : Nat} (i : Nat) (b : Bool) (rs : List Row) (rh : ∀r∈rs,r.length≤N) :
    (digitsT i b rs).value=Words.digits (i,b) rs ∧ (digitsT i b rs).ticks≤2+rs.length*(N+8) := by
  induction rs with
  | nil => simp [digitsT,Words.digits]
  | cons r rs ih =>
    have cell := read_cell r i; have bound := rh r (.head _)
    have h := ih (fun z hz => rh z (.tail _ hz))
    simp only [digitsT,Words.digits,Sat,cell.1,h.1,true_and,List.length_cons,Nat.succ_mul rs.length]
    omega

def wordT (g : Frame) (i : Nat) (b : Bool) : Work Nat :=
  let w := digitsT i b g.rs; ⟨2*w.value,w.ticks+2⟩

def maskT (g : Frame) (j : Nat) : Work Nat :=
  let c := readCell g.cs j
  let row := c.value.getD []
  let ls := clauseLits g.nv row
  let ws := visitMap (fun (l : Lit) => wordT g l.1 l.2) ls
  ⟨(g.data-1) ^^^ union ws.value,
    c.ticks+g.nv*(4*row.length+12)+ws.ticks+4*ls.length+12⟩

def wordBudget (N : Nat) := 4+N*(N+8)
def queryBudget (N : Nat) := (N+1)+N*(4*N+12)+(1+N*(wordBudget N+3))+10*N+32

structure Fits (g : Frame) (N : Nat) : Prop where
  flags : g.fs.length≤N
  clauses : g.cs.length≤N
  width : g.nv≤N
  id : g.iw≤N
  count : g.rs.length≤N
  rows : ∀r∈g.rs,r.length≤N
  shape : ∀c∈g.cs,c.length≤N

theorem word_time (g : Frame) {N : Nat} (fit : Fits g N) (i : Nat) (b : Bool) :
    (wordT g i b).value=word g.rs (i,b) ∧ (wordT g i b).ticks≤wordBudget N := by
  have h := digits_time i b g.rs fit.rows
  have mul := Nat.mul_le_mul_right (N+8) fit.count
  simp [wordT,word,wordBudget,h.1]; omega

theorem mask_time (g : Frame) {N : Nat} (fit : Fits g N) (j : Nat) :
    (maskT g j).value=(g.data-1) ^^^ allowed g.nv g.rs (g.cs[j]?.getD []) ∧
    (maskT g j).ticks≤queryBudget N := by
  let row := g.cs[j]?.getD []
  have small : row.length≤N := by
    cases eq : g.cs[j]? with
    | none => simp [row,eq]
    | some c => simpa [row,eq] using fit.shape c (List.mem_of_getElem? eq)
  let ls := clauseLits g.nv row
  have len : ls.length≤N := Nat.le_trans (List.length_filterMap_le _ _)
    (by simpa using fit.width : (List.range g.nv).length≤N)
  have ws := visit_map ls (fun l : Lit => wordT g l.1 l.2) (fun l _ => (word_time g fit l.1 l.2).2)
  have cell := read_cell g.cs j
  have wc := Nat.mul_le_mul_right (wordBudget N+3) len
  have scan := Nat.mul_le_mul fit.width (show 4*row.length+12≤4*N+12 by omega)
  simp only [maskT,cell.1]
  change _ ∧ (readCell g.cs j).ticks+g.nv*(4*row.length+12)+_+4*ls.length+12≤_
  constructor
  · change (g.data-1) ^^^ union (visitMap _ ls).value=(g.data-1) ^^^ union (ls.map (word g.rs))
    rw [ws.1]
    congr 2
    exact List.map_congr_left (fun l _ => (word_time g fit l.1 l.2).1)
  · change (readCell g.cs j).ticks+g.nv*(4*row.length+12)+(visitMap (fun l : Lit => wordT g l.1 l.2) ls).ticks+4*ls.length+12≤_
    have cs := fit.clauses; unfold queryBudget; omega

inductive Op | plus | sub | mul | xor | bor

def Op.apply : Op → Nat → Nat → Nat
  | .plus => (·+·) | .sub => (·-·) | .mul => (·*·) | .xor => (·^^^·) | .bor => (·|||·)

/-- Straight-line scalar expressions for a card. All data-dependent traversals
are confined to the four explicitly priced table operations. -/
inductive Scalar where
  | num (v : Nat) | flag (i : Nat) | sign (i : Nat) (b : Bool) | mask (j : Nat) | ident (i : Nat)
  | bin (op : Op) (l r : Scalar) | ite (c t e : Scalar)

instance : OfNat Scalar k where ofNat := .num k
instance : Add Scalar := ⟨.bin .plus⟩
instance : Mul Scalar := ⟨.bin .mul⟩
instance : Sub Scalar := ⟨.bin .sub⟩

def Scalar.run (g : Frame) : Scalar→Work Nat
  | .num v => ⟨v,1⟩
  | .flag i => let r := readCell g.fs i; ⟨(r.value.getD false).toNat,r.ticks+2⟩
  | .sign i b => wordT g i b
  | .mask j => maskT g j
  | .ident i => ⟨Guards.idWord g.iw i,8*g.iw+2⟩
  | .bin o x y =>
    let a := x.run g; let b := y.run g
    ⟨o.apply a.value b.value,a.ticks+b.ticks+4⟩
  | .ite c t e =>
    let v := c.run g; let b := if v.value=0 then e.run g else t.run g
    ⟨b.value,v.ticks+b.ticks+3⟩

def Scalar.nodes : Scalar→Nat
  | .bin _ a b => a.nodes+b.nodes+1
  | .ite c t e => c.nodes+t.nodes+e.nodes+1
  | _ => 1

def unitBudget (N : Nat) := queryBudget N + wordBudget N + 10*N+16

theorem scalar_time (g : Frame) {N : Nat} (h : Fits g N) (e : Scalar) :
    (e.run g).ticks≤e.nodes*unitBudget N := by
  induction e with
  | num => simp [Scalar.run,Scalar.nodes,unitBudget]
  | flag i => have a := (read_cell g.fs i).2; have b := h.flags; simp [Scalar.run,Scalar.nodes,unitBudget]; omega
  | sign i b => have a := (word_time g h i b).2; simp [Scalar.run,Scalar.nodes,unitBudget]; omega
  | mask j => have a := (mask_time g h j).2; simp [Scalar.run,Scalar.nodes,unitBudget]; omega
  | ident i => have a := h.id; simp [Scalar.run,Scalar.nodes,unitBudget]; omega
  | bin op a b ia ib =>
    simp only [Scalar.run,Scalar.nodes,Nat.add_mul,Nat.one_mul]
    have z : 4≤unitBudget N := by unfold unitBudget; omega
    omega
  | ite c t e ic it ie =>
    simp only [Scalar.run,Scalar.nodes,Nat.add_mul,Nat.one_mul]
    have z : 3≤unitBudget N := by unfold unitBudget; omega
    split <;> omega

def blk (base : Nat) (high low : Scalar) := Scalar.num base*high+low
def st (g : Frame) (k : Nat) := blk 8 (blk g.idPair (.num (3*g.nv-k)) (.ident (k/3))) (.num (if k%3==1 then 5 else 3))
def start (i : Nat) := Scalar.ite (.flag i) (.bin .bor (.sign i true) (.sign i false)) (.sign i true)
def finish (i : Nat) := Scalar.ite (.flag i) 1 (.sign i false)
def sc (g : Frame) (k : Nat) (s : Scalar) := blk g.low (st g k) (4*s+2)

def payload (g : Frame) (attack : Bool) : Compiler.Card → Scalar
  | .gate k =>
    if k=3*g.nv-1 then
      if attack then .num (g.payload-1)-sc g (3*g.nv-1) (finish (g.nv-1)) else .num (g.payload-2)
    else
      let a := if k%3=2 then 4*(.num (g.data-1)-(if attack then finish (k/3) else start (k/3+1))) else 0
      blk g.low (.num (g.clock-1)-st g (if attack then k else k+1)) a
  | .var i b =>
    let low := Scalar.ite (.flag i) (if attack then (if b then 4 else 0) else 4* .sign i b) (4* .sign i (!attack))
    blk g.low (blk 8 (.bin .xor (.num (g.idPair-1)) (.ident i)) 4) low
  | .clause j => blk g.low 2 (4* .mask j+(if attack then 0 else 1))

def physical (g : Frame) (attack : Bool) (a : Compiler.Card) :=
  let suit := group a
  let tag := 2*blk g.label (.num suit) (.num (g.label-1-suit))
  .num g.lift+(2*blk g.payload tag (payload g attack a)+(if attack then 0 else 1))

theorem expr_nodes (g : Frame) (side : Bool) (a : Compiler.Card) : (physical g side a).nodes≤128 := by
  cases a <;> cases side <;> simp only [physical,payload] <;> repeat' split
  all_goals apply of_decide_eq_true; rfl

end UnaryGarden.Cost
