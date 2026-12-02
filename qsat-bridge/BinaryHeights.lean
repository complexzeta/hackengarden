import HackengardenCore

namespace Hackengarden
open GardenFormula XorBounds VariableGates SuitedGame

/-- All coordinates in a payload are small integers. Clause coordinates inspect
    a single cell of the signed incidence matrix. -/
def payloadDigit (I : Instance) (atk : Bool) (a : Act) (j : Nat) : Bool :=
  let capDigit (k : Nat) (low : Bool) := if j<k then low else decide (j<width I.n)
  match a with
  | .clause c => decide (j<width I.n) && !allowed I c j
  | .ex i | .closing i =>
    capDigit (3*i+3) (decide (j=(if atk then 3*i else 3*i+2)))
  | .opening i =>
    if atk then capDigit (3*i+4) (decide (j=3*i+2) || decide (j=3*i+1))
    else capDigit (3*i+3) (decide (j=3*i+1))

private theorem cap_digit (k d p j : Nat) (hk : k≤d) (hp : p<2^k) :
    (cap k (d-k) p).testBit j =
    (if j<k then p.testBit j else decide (j<d)) := by
  rw [cap,block,Nat.testBit_two_pow_mul_add _ hp,Nat.testBit_two_pow_sub_one]
  split
  · rfl
  · apply decide_eq_decide.mpr; omega

private theorem one_digit (j : Nat) : Nat.testBit 1 j = decide (j=0) := by
  simpa [eq_comm] using (Nat.testBit_two_pow (n:=0) (m:=j))

private theorem tf_bits (i j : Nat) : (T i+F i).testBit j =
    (decide (j=3*i+2) || decide (j=3*i+1)) := by
  have hi : F i<2^(3*i+2) := by rw [←T_pow]; have h := scale i; omega
  rw [T_pow,show 2^(3*i+2)+F i=2^(3*i+2)*1+F i by simp,
    Nat.testBit_two_pow_mul_add _ hi]
  by_cases eq : j = 3*i+2
  · subst j; simp
  · by_cases lt : j<3*i+2
    · simp [lt,eq,F,Nat.testBit_two_pow,eq_comm]
    · have h : j≠3*i+1 := by omega
      have ne : j-(3*i+2)≠0 := by omega
      simp [lt,eq,h,ne,one_digit]

theorem payload_digit_correct (I : Instance) (a : Act) (h : Valid I a) (atk : Bool) (j : Nat) :
    payloadDigit I atk a j = (masks I atk a).testBit j := by
  cases a with
  | clause c => simp [payloadDigit,masks,clauseMask,bits_spec]
  | ex i | opening i | closing i =>
    have hi := h.1
    have sc := scale i
    have h3 := S_pow i
    have h4 : 2^(3*i+4)=2*S i := by rw [Nat.pow_succ,← S_pow]; omega
    cases atk <;> simp only [masks,payloadDigit,Bool.false_eq_true,if_false,if_true] <;>
      rw [cap_digit _ _ _ _ (by dsimp [width]; omega) (by omega)] <;>
      first | simp only [tf_bits] | skip <;> simp [K,F,T_pow,Nat.testBit_two_pow,eq_comm]

def baseMask (I : Instance) (atk : Bool) (a : Act) :=
  2*(card I atk a).mask + (if atk then 0 else 1)

/-- Binary digits of the wrapper's high card, still in height-minus-one convention. -/
def highDigit (I : Instance) (atk : Bool) (a : Act) (j : Nat) : Bool :=
  if j≥field I then decide (j=field I)
  else if j=0 then !atk
  else if j-1<width I.n then payloadDigit I atk a (j-1)
  else decide (j-1-width I.n=a.suit+1)

theorem high_digit_correct (I : Instance) (atk : Bool) (a : Act) (hw : Valid I a) (j : Nat) :
    highDigit I atk a j=(2^(field I)+baseMask I atk a).testBit j := by
  have small : baseMask I atk a<2^(field I) := by
    have h := physical_bound I hw atk; cases atk <;> simp [baseMask] <;> omega
  rw [show 2^(field I)+baseMask I atk a=2^(field I)*1+baseMask I atk a by simp,
    Nat.testBit_two_pow_mul_add _ small]
  by_cases high : field I≤j
  · have hl : ¬j<field I := by omega
    simp [highDigit,high,hl,one_digit,show j-field I=0 ↔ j=field I by omega]
  · have hl : j<field I := by omega
    simp only [highDigit,high,if_false,hl,if_true]
    let v := if atk then 0 else 1
    have hv : v<2^1 := by cases atk <;> decide +revert
    change _ = (2^1*(card I atk a).mask+v).testBit j
    rw [Nat.testBit_two_pow_mul_add _ hv]
    by_cases zero : j=0
    · subst j; cases atk <;> simp [v]
    · have ne : ¬j<1 := by omega
      simp only [zero,ne,if_false,Card.mask,block,Nat.testBit_two_pow_mul_add _ (card I atk a).payload.isLt]
      by_cases lo : j-1<width I.n
      · simp [lo,card,Nat.mod_eq_of_lt (masks_fit I atk a hw),payload_digit_correct I a hw]
      · simp [lo,card,tag,Nat.testBit_two_pow,eq_comm]

/-- Explicit binary output. Adding one converts each emitted cut mask to the physical height. -/
def digits (w : Nat) (f : Nat → Bool) := (List.range w).map f

def increment : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::increment bs

def readNat : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*readNat bs

theorem inc_value (bs : List Bool) : readNat (increment bs)=readNat bs+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [increment,readNat,ih] <;> omega

theorem digits_value (w : Nat) (x : Nat) (hx : x<2^w) :
    readNat (digits w (x.testBit ·))=x := by
  induction w generalizing x with
  | zero => have z : x=0 := by simp at hx; omega
            simp [digits,readNat,z]
  | succ w ih =>
    rw [Nat.pow_succ] at hx
    have he : ((List.range w).map Nat.succ).map (x.testBit ·) =
        (List.range w).map ((x/2).testBit ·) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro i _
      exact (Nat.testBit_div_two_pow (n:=1) x i).symm
    rw [digits,List.range_succ_eq_map]; simp only [List.map_cons,he,readNat]
    rw [←digits,ih _ (by omega),Nat.testBit_zero]
    split <;> simp_all <;> omega

def flowerWord (I : Instance) (atk : Bool) (a : Act) :=
  increment (digits (field I+1) (highDigit I atk a))

theorem flowerWord_correct (I : Instance) (atk : Bool) (a : Act) (hv : Valid I a) :
    readNat (flowerWord I atk a) = 2^(field I)+baseMask I atk a+1 := by
  have hs := physical_bound I hv atk
  unfold flowerWord; rw [inc_value]
  have eq : highDigit I atk a = ((2^(field I)+baseMask I atk a).testBit ·) :=
    funext (high_digit_correct I atk a hv)
  rw [eq,digits_value]
  rw [Nat.pow_succ]
  cases atk <;> simp_all [baseMask] <;> omega

end Hackengarden


namespace Hackengarden
open GardenFormula BareWrapper

/-- A wire in the generator is a constant, a possible polarity of one input
    quantifier, or the absence of one literal in the finite input table. -/
inductive Wire where
  | constant (b : Bool)
  | quant (i : Nat) (b : Bool)
  | noLiteral (c i : Nat) (b : Bool)
deriving DecidableEq, Repr

def Wire.eval (I : Instance) : Wire → Bool
  | .constant b => b
  | .quant i b => decide (I.univ i=b)
  | .noLiteral c i b => decide (I.literal c i ≠ some b)

def shape (n c : Nat) : Instance := ⟨n,c,fun _ => false,fun _ _ => none⟩

def digitWire (n c : Nat) (atk : Bool) (a : Act) (j : Nat) : Wire :=
  match a with
  | .clause t =>
    if 0<j ∧ j-1<width n ∧ j<field (shape n c) then
      if (j-1)%3=1 then .noLiteral t ((j-1)/3) false
      else if (j-1)%3=2 then .noLiteral t ((j-1)/3) true else .constant true
    else .constant (highDigit (shape n c) atk a j)
  | _ => .constant (highDigit (shape n c) atk a j)

theorem digitWire_correct (I : Instance) (atk : Bool) (a : Act) (j : Nat) :
    (digitWire I.n I.c atk a j).eval I=highDigit I atk a j := by
  cases a with
  | ex | opening | closing => rfl
  | clause c =>
    by_cases top : field I≤j
    · have same : field (shape I.n I.c)=field I := rfl
      simp [digitWire,highDigit,same,show ¬j<field I by omega,top,Wire.eval]
    · have jsmall : j<field I := by omega
      by_cases z : j=0
      · subst j; simp [digitWire,highDigit,field,shape,Wire.eval]
      · by_cases lo : j-1<width I.n
        · have hi : 0<j := by omega
          change (if _ then _ else _ : Wire).eval I = _
          rw [if_pos (show 0<j ∧ j-1<width I.n ∧ j<field (shape I.n I.c) from ⟨hi,lo,jsmall⟩)]
          simp only [highDigit,top,if_false,z,lo,if_true,payloadDigit,decide_true,Bool.true_and,allowed]
          by_cases a : (j-1)%3=1 <;> by_cases b : (j-1)%3=2 <;> simp_all [Wire.eval]
        · simp only [digitWire,highDigit,show field (shape I.n I.c)=field I from rfl,
            lo,false_and,and_false,if_false,top,z,Wire.eval]
          simp only [highDigit,show field (shape I.n I.c)=field I from rfl,top,z,lo,if_false,shape]
          apply decide_eq_decide.mpr; rfl

def enabled : Act → Wire
  | .ex i => .quant i false
  | .opening i | .closing i => .quant i true
  | .clause _ => .constant true

def candidates (n c : Nat) := (List.range n).flatMap (fun i => [Act.ex i,.opening i,.closing i]) ++
  (List.range c).map Act.clause

private theorem constant_sum (xs : List α) (v : Nat) : (xs.map (fun _ => v)).sum = xs.length*v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]; omega

theorem candidates_len (n c : Nat) : (candidates n c).length=3*n+c := by
  simp [candidates,Nat.mul_comm,constant_sum]

theorem select_candidates (I : Instance) :
    (candidates I.n I.c).filter (fun a => (enabled a).eval I)=cards I := by
  have h (ls : List Nat) : (ls.flatMap (fun i => [Act.ex i,.opening i,.closing i])).filter
      (fun a => (enabled a).eval I)=ls.flatMap (varCards I) := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.filter_append,ih]
      cases e : I.univ i <;> simp [varCards,enabled,Wire.eval,e]
  unfold candidates cards
  rw [List.filter_append,h]
  congr 1
  exact List.filter_eq_self.2 (fun a ha => by obtain ⟨_,_,rfl⟩ := List.mem_map.1 ha; rfl)

structure Slot where
  present : Wire
  digits : List Wire
deriving Repr

def buildSlots (n c : Nat) (atk : Bool) : List Slot :=
  let w := field (shape n c)+1
  let low := ⟨Wire.constant true,(List.range w).map (fun j => Wire.constant (atk && decide (j=3*n+1)))⟩
  low :: (candidates n c).map (fun a => ⟨enabled a,(List.range w).map (digitWire n c atk a)⟩)

def emit (I : Instance) (program : List Slot) := (program.filter (fun s => s.present.eval I)).map
  (fun s => increment (s.digits.map (Wire.eval I)))

private theorem emit_high (I : Instance) (atk : Bool) :
  (emit I ((buildSlots I.n I.c atk).tail)).map readNat =
    (cards I).map (fun a => 2^(field I)+baseMask I atk a+1) := by
  let candidate (a : Act) : Slot := ⟨enabled a,(List.range (field I+1)).map (digitWire I.n I.c atk a)⟩
  change (((candidates I.n I.c).map candidate).filter _ |>.map _).map readNat=_
  rw [List.filter_map, List.map_map,List.map_map]
  change ((candidates I.n I.c).filter (fun a => (enabled a).eval I)).map _=_
  rw [select_candidates]
  apply List.map_congr_left
  intro a ha
  simpa [candidate,flowerWord,digits,List.map_map,Function.comp_def,digitWire_correct] using
    flowerWord_correct I atk a ((card_valid I a).1 ha)

theorem emitted_heights (I : Instance) (atk : Bool) :
    (emit I (buildSlots I.n I.c atk)).map readNat = ((if atk then red I else blue I).map Nat.succ) := by
  let mask := if atk then seed I else 0
  have eqS : seed I=2^(3*I.n+1) := by simp [seed,K,Nat.pow_succ,Nat.mul_comm]
  have small : mask<2^(field I+1) := by
    have se := small_seed I
    have pos := Nat.two_pow_pos (field I)
    dsimp [mask]; split <;> rw [Nat.pow_succ] <;> omega
  have wb (j : Nat) : (atk && decide (j=3*I.n+1))=mask.testBit j := by
    cases atk <;> simp [mask,eqS,Nat.testBit_two_pow,eq_comm]
  have low : readNat (increment (digits (field I+1) (fun j => atk && decide (j=3*I.n+1))))=mask+1 := by
    rw [inc_value,show (fun j => atk && decide (j=3*I.n+1))=(mask.testBit ·) from funext wb,digits_value _ _ small]
  have all := emit_high I atk
  change _::(emit I ((buildSlots I.n I.c atk).tail)).map readNat=_
  rw [all]
  change readNat (increment (((List.range (field I+1)).map _).map (Wire.eval I)))::_=_
  simp only [List.map_map,Function.comp_def,Wire.eval] at *
  rw [show readNat (increment ((List.range (field I+1)).map (fun j => _)))=mask+1 from low]
  cases atk <;> simp [mask,red,blue,liftHand,baseA,baseB,attackCards,defenseCards,
    List.map_map,Function.comp_def,baseMask,Nat.add_assoc]

def wireCount (prog : List Slot) := (prog.map (fun s => s.digits.length+1)).sum

/-- Exact count of input tests and constants in either fixed-shape generator.
    Dimensions determine the entire program before the input bits are read. -/
theorem encoder_wires (n c : Nat) (atk : Bool) :
    wireCount (buildSlots n c atk)=(3*n+c+1)*(field (shape n c)+2) := by
  simp only [wireCount,buildSlots,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,List.length_map,List.length_range,constant_sum,candidates_len]; rw [Nat.succ_mul (3*n+c)]; exact Nat.add_comm _ _

end Hackengarden


namespace Hackengarden
open GardenFormula

structure Work (α : Type) where
  value : α
  ticks : Nat

/-- A sequential table access, including the final cell or list-end test. -/
def readCell : List α → Nat → Work (Option α)
  | [],_ => ⟨none,1⟩
  | a::_,0 => ⟨some a,1⟩
  | _::xs,i+1 => let r := readCell xs i; ⟨r.value,r.ticks+1⟩

theorem read_cell (xs : List α) (i : Nat) :
    (readCell xs i).value=xs[i]? ∧ (readCell xs i).ticks≤xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [readCell]
  | cons a xs ih => cases i with
    | zero => simp [readCell]
    | succ i => obtain ⟨v,t⟩ := ih i; simp [readCell,v]; omega

def formulaSize (f : QCNF) := 1+f.quantifiers.length+f.rows.length+(f.rows.map List.length).sum

private theorem row_length {ls : List (List α)} (r : List α) (h : r∈ls) : r.length≤(ls.map List.length).sum := by
  induction ls with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.1 h with rfl|ht
    · simp
    · have b := ih ht; simp only [List.map_cons,List.sum_cons]; omega

def readWire (f : QCNF) : Wire → Work Bool
  | .constant b => ⟨b,1⟩
  | .quant i b => let t := readCell f.quantifiers i; ⟨decide (t.value.getD false=b),t.ticks+1⟩
  | .noLiteral c i b =>
    let r := readCell f.rows c
    let t := readCell (r.value.getD []) i
    ⟨decide (t.value.getD none ≠ some b),r.ticks+t.ticks+1⟩

theorem read_wire (f : QCNF) (w : Wire) :
    (readWire f w).value=w.eval f.toInstance ∧ (readWire f w).ticks≤formulaSize f+3 := by
  cases w with
  | constant => simp [readWire,Wire.eval]
  | quant i b =>
    have q := read_cell f.quantifiers i
    refine ⟨?_,?_⟩
    · simp only [readWire,Wire.eval,QCNF.toInstance,q.1]
      apply decide_eq_decide.mpr; rfl
    · change (readCell f.quantifiers i).ticks+1≤1+f.quantifiers.length+f.rows.length+(f.rows.map List.length).sum+3
      omega
  | noLiteral c i b =>
    have q := read_cell f.rows c
    have t := read_cell ((readCell f.rows c).value.getD []) i
    have len : ((readCell f.rows c).value.getD []).length≤(f.rows.map List.length).sum := by
      rw [q.1]
      cases e : f.rows[c]? with
      | none => simp
      | some r => exact row_length r (List.mem_of_getElem? e)
    refine ⟨?_,?_⟩
    · change decide ((readCell ((readCell f.rows c).value.getD []) i).value.getD none ≠ some b) = _
      rw [t.1,q.1]; rfl
    · dsimp only [readWire,formulaSize]; omega

def readDigits (f : QCNF) : List Wire → Work (List Bool)
  | [] => ⟨[],1⟩
  | a::as => let x := readWire f a; let t := readDigits f as
             ⟨x.value::t.value,x.ticks+t.ticks+2⟩

theorem read_digits (f : QCNF) (ws : List Wire) :
    (readDigits f ws).value=ws.map (Wire.eval f.toInstance) ∧
      (readDigits f ws).ticks≤1+ws.length*(formulaSize f+5) := by
  induction ws with
  | nil => simp [readDigits]
  | cons a ws ih =>
    have wa := read_wire f a
    simp only [readDigits,List.map_cons,List.length_cons,Nat.succ_mul,ih.1,wa.1,true_and]
    omega

def addOne : List Bool → Work (List Bool)
  | [] => ⟨[true],2⟩
  | false::xs => ⟨true::xs,2⟩
  | true::xs => let r := addOne xs; ⟨false::r.value,r.ticks+2⟩

theorem add_one (xs : List Bool) :
    (addOne xs).value=increment xs ∧ (addOne xs).ticks≤2*xs.length+2 ∧ (increment xs).length≤xs.length+1 := by
  induction xs with
  | nil => simp [addOne,increment]
  | cons b xs ih => cases b <;> simp [addOne,increment,ih.1] <;> omega

/-- Each tick is charged for a wire operation, sequential cell access, list
    construction or control step, or one carry step of binary increment. -/
def runBits (f : QCNF) : List Slot → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | s::ss =>
    let e := readWire f s.present
    let rest := runBits f ss
    if e.value then
      let digits := readDigits f s.digits
      let w := addOne digits.value
      ⟨w.value::rest.value,e.ticks+rest.ticks+digits.ticks+w.ticks+3⟩
    else ⟨rest.value,e.ticks+rest.ticks+2⟩

theorem run_bits (f : QCNF) (ss : List Slot) :
    (runBits f ss).value=emit f.toInstance ss ∧
      (runBits f ss).ticks ≤ 1+wireCount ss*(formulaSize f+10) := by
  induction ss with
  | nil => simp [runBits,emit,wireCount]
  | cons s ss ih =>
    have e := read_wire f s.present
    have w := read_digits f s.digits
    have a := add_one (readDigits f s.digits).value
    have l : (readDigits f s.digits).value.length=s.digits.length := by rw [w.1,List.length_map]
    have cnt : wireCount (s::ss)=s.digits.length+1+wireCount ss := rfl
    cases h : s.present.eval f.toInstance <;>
      simp only [runBits,e.1,h,Bool.false_eq_true,if_false,if_true,emit,List.filter_cons,h,List.map_cons,
        ih.1,a.1,w.1,List.length_map,true_and,cnt,Nat.add_mul,Nat.one_mul, Nat.mul_add] at *
    all_goals first | omega | exact ⟨congrArg (· :: _) a.1,by omega⟩

/-- Sequential evaluation from the finite prenex-CNF lists to the binary
    physical heights of either hand, including the final ripple carry. -/
theorem sequential_encoder (f : QCNF) (atk : Bool) :
    let n := f.quantifiers.length
    let c := f.rows.length
    let r := runBits f (buildSlots n c atk)
    r.value.map readNat = ((if atk then red f.toInstance else blue f.toInstance).map Nat.succ) ∧
    r.ticks ≤ 1+((3*n+c+1)*(5*n+2*c+8))*(formulaSize f+10) := by
  have h := run_bits f (buildSlots f.quantifiers.length f.rows.length atk)
  dsimp only
  refine ⟨h.1 ▸ emitted_heights f.toInstance atk,?_⟩
  rw [encoder_wires] at h
  have e : field (shape f.quantifiers.length f.rows.length)+2=5*f.quantifiers.length+2*f.rows.length+8 := by
    simp [field,shape,width]; omega
  rw [e] at h
  exact h.2

end Hackengarden
