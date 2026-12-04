import UnaryGuards
import UnaryVariable
import UnaryFinish
import UnaryCertificates
import UnaryProtocol
import UnarySpace

/-! The uniform reduction on nonempty normalized quantified 3-CNF. Columns and
quantifiers are in outermost-first order. A row is a clause and contains one
optional sign per variable. All natural numbers in the output are cut bounds. -/
namespace UnaryGarden.Compiler
open XorBounds Cover Words

structure Input where
  flags : List Bool
  cs : List Request
  nonempty : flags ≠ []
  shape : ∀ c∈cs,c.length=flags.length
  short : ∀ c∈cs,fixed c≤3

def n (f : Input) := f.flags.length
def count (f : Input) := 3*n f
def allQ (f : Input) (i : Nat) := f.flags[i]?.getD false
def blank (f : Input) : Request := List.replicate (n f) none
def matrix (f : Input) := blank f :: f.cs
def rows (f : Input) := family (n f) (requests (n f) (matrix f))
def dataWidth (f : Input) := (rows f).length+2
def lowWidth (f : Input) := dataWidth f+2
def idWidth (f : Input) := (n f).log2+1
def clockWidth (f : Input) := ((count f).log2+1)+2*idWidth f+3
def depth (f : Input) := clockWidth f+lowWidth f
def sign (f : Input) (i : Nat) (b : Bool) := word (rows f) (i,b)
def startData (f : Input) (i : Nat) :=
  if allQ f i then sign f i true ||| sign f i false else sign f i true
def endData (f : Input) (i : Nat) := if allQ f i then 1 else sign f i false
def stage (f : Input) (k : Nat) := Guards.stage (idWidth f) (count f-k) (k/3) (k%3==1)
def score (f : Input) (k s r : Nat) := block (lowWidth f) (stage f k) (4*s+r)
def initial (f : Input) := score f 0 (startData f 0) 2
def threshold (f : Input) := score f (count f-1) (endData f (n f-1)) 2

inductive Card where
  | gate (k : Nat)
  | var (i : Nat) (second : Bool)
  | clause (j : Nat)
deriving Repr, DecidableEq

def group : Card → Nat
  | .gate k => 3*k
  | .var i _ => 3*i+1
  | .clause j => 3*j+2

def variables (f : Input) (i : Nat) : List Card :=
  if allQ f i then [.var i false,.var i true] else [.var i false]

def deck (f : Input) (i : Nat) : Nat → List Card
  | 0 => []
  | k+1 => [.gate (3*i),.gate (3*i+1),.gate (3*i+2)] ++ variables f i ++ deck f (i+1) k

def cards (f : Input) := deck f 0 (n f) ++ (List.range f.cs.length).map Card.clause

def Valid (f : Input) : Card → Prop
  | .gate k => k<count f
  | .var i b => i<n f ∧ (b=true → allQ f i=true)
  | .clause j => j<f.cs.length

def InDeck (f : Input) (i k : Nat) : Card → Prop
  | .gate j => 3*i≤j ∧ j<3*(i+k)
  | .var j b => i≤j ∧ j<i+k ∧ (b=true → allQ f j=true)
  | .clause _ => False

theorem deck_mem (f : Input) (i k : Nat) (a : Card) : a∈deck f i k ↔ InDeck f i k a := by
  induction k generalizing i with
  | zero => cases a <;> simp [deck,InDeck] <;> omega
  | succ k ih =>
    have vars (j : Nat) (c : Card) : c∈variables f j ↔ c=.var j false ∨ (allQ f j=true ∧ c=.var j true) := by
      cases h : allQ f j <;> simp [variables,h]
    cases a with
    | gate j => simp [deck,ih,InDeck,vars]; omega
    | clause j => simp [deck,ih,InDeck,vars]
    | var j b =>
      cases b <;> simp [deck,ih,InDeck,vars] <;> by_cases e : j=i <;> cases hj : allQ f j <;> simp_all <;> omega

theorem valid_iff (f : Input) (a : Card) : a∈cards f ↔ Valid f a := by
  cases a <;> simp [cards,deck_mem,InDeck,Valid,count]

def cl (f : Input) (j : Nat) := f.cs[j]?.getD []
def mask (f : Input) (j : Nat) := top (dataWidth f) ^^^ allowed (n f) (rows f) (cl f j)

def gateLow (f : Input) (k : Nat) (attack : Bool) :=
  if k%3=2 then 4*(top (dataWidth f) - (if attack then endData f (k/3) else startData f (k/3+1))) else 0

def bound (f : Input) (attack : Bool) : Card → Nat
  | .gate k =>
    if k=count f-1 then
      (if attack then top (depth f)-threshold f else top (depth f)-1)
    else block (lowWidth f) (top (clockWidth f)-stage f (if attack then k else k+1)) (gateLow f k attack)
  | .var i b =>
    let low := if allQ f i then (if attack then (if b then 4 else 0) else 4*sign f i b)
               else 4*sign f i (!attack)
    block (lowWidth f) (Guards.variableMask (idWidth f) i) low
  | .clause j => block (lowWidth f) 2 (4*mask f j+(if attack then 0 else 1))

def card (f : Input) (attack : Bool) (a : Card) : Cert.C := (group a,bound f attack a)
def hand (f : Input) (attack : Bool) := (cards f).map (card f attack)
def labelWidth (f : Input) := (3*(count f+f.cs.length+1)).log2+1
def garden (f : Input) := Cert.draw (labelWidth f) (depth f) (Physical.field (labelWidth f) (depth f))
  (initial f) (hand f true) (hand f false)

theorem pos_n (f : Input) : 0<n f := by
  have h := f.nonempty
  exact List.length_pos_iff.mpr h

theorem matrix_shape (f : Input) (c : Request) (hc : c∈matrix f) : c.length=n f := by
  rcases List.mem_cons.1 hc with rfl|h
  · simp [blank]
  · exact f.shape _ h

theorem matrix_short (f : Input) (c : Request) (hc : c∈matrix f) : fixed c≤3 := by
  rcases List.mem_cons.1 hc with rfl|h
  · have hh (k : Nat) : fixed (List.replicate k none)=0 := by
      induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ,fixed] using ih
    simp [blank,hh]
  · exact f.short _ h

theorem sign_pos (f : Input) {i : Nat} (hi : i<n f) (b : Bool) : 0<sign f i b := by
  have h := Words.membership (matrix_short f) (matrix_shape f) (l:=(i,b)) hi (List.Mem.head (f.cs))
  change (word (rows f) (i,b) &&& _ = word (rows f) (i,b) ↔ InClause (blank f) (i,b)) at h
  apply Nat.pos_of_ne_zero
  intro eq
  change word (rows f) (i,b)=0 at eq
  have bad := h.1 (by simp [eq])
  simp [InClause,blank,List.getElem?_replicate,hi] at bad

theorem top_lt (k : Nat) : top k<2^k := by unfold top; have := Nat.two_pow_pos k; omega

theorem block_fit {d h t p : Nat} (hh : t<2^h) (hp : p<2^d) : block d t p<2^(h+d) := by
  have m := Nat.mul_le_mul_left (2^d) (show t+1≤2^h by omega)
  rw [Nat.mul_add,Nat.mul_one] at m
  unfold block; rw [Nat.pow_add,Nat.mul_comm (2^h)]; omega

theorem rank_div (f : Input) (k : Nat) : stage f k / 2^3 / 2^(2*idWidth f) = count f-k := by
  unfold stage Guards.stage
  rw [block_div _ _ _ (by split <;> decide),block_div _ _ _ (Guards.width _ _)]

theorem stage_lt (f : Input) {a b : Nat} (h : a<b) (hb : b<count f) : stage f b < stage f a := by
  have small (d x y : Nat) (h : x≤y) : x/2^d≤y/2^d :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_trans (Nat.div_mul_le_self _ _) h)
  apply Nat.lt_of_not_ge; intro le
  have q := small (2*idWidth f) _ _ (small 3 _ _ le)
  rw [rank_div,rank_div] at q
  omega

theorem stage_odd (f : Input) (k : Nat) : stage f k % 2 = 1 := by
  unfold stage Guards.stage block; split <;> omega

theorem stage_fit (f : Input) (k : Nat) : stage f k<2^(clockWidth f) := by
  apply block_fit (block_fit _ (Guards.width _ _)) (by split <;> decide)
  have h : count f<2^((count f).log2+1) := Nat.lt_log2_self
  omega

theorem word_fit (f : Input) (i : Nat) (b : Bool) : sign f i b<2^(dataWidth f) := word_size _ _
theorem start_fit (f : Input) (i : Nat) : startData f i<2^(dataWidth f) := by
  unfold startData; split
  · exact Nat.or_lt_two_pow (word_fit _ _ _) (word_fit _ _ _)
  · exact word_fit _ _ _
theorem end_fit (f : Input) (i : Nat) : endData f i<2^(dataWidth f) := by
  unfold endData; split
  · unfold dataWidth; rw [Nat.pow_add]; have := Nat.two_pow_pos (rows f).length; omega
  · exact word_fit _ _ _
theorem low_fit (f : Input) {s r : Nat} (h : s<2^(dataWidth f)) (hr : r<4) : 4*s+r<2^(lowWidth f) := by
  unfold lowWidth; rw [Nat.pow_add]; omega
theorem score_fit (f : Input) (k : Nat) {s r : Nat} (h : s<2^(dataWidth f)) (hr : r<4) :
    score f k s r<2^(depth f) := block_fit (stage_fit _ _) (low_fit f h hr)

theorem mask_fit (f : Input) (j : Nat) : mask f j<2^(dataWidth f) := by
  have small (ls : List Nat) (h : ∀ x∈ls,x<2^(dataWidth f)) : union ls<2^(dataWidth f) := by
    induction ls with
    | nil => exact Nat.two_pow_pos _
    | cons a as ih => exact Nat.or_lt_two_pow (h a (.head _)) (ih (fun z hz => h z (.tail _ hz)))
  apply Nat.xor_lt_two_pow (top_lt _) (small _ _)
  intro x hx; obtain ⟨l,_,rfl⟩ := List.mem_map.1 hx
  exact word_size _ _

theorem varmask_fit (f : Input) (i : Nat) : Guards.variableMask (idWidth f) i<2^(clockWidth f) := by
  have h := block_fit (Nat.xor_lt_two_pow (top_lt _) (Guards.width (idWidth f) i)) (d:=3) (p:=4) (by decide)
  have m := Nat.pow_le_pow_right (by decide : 0<2) (show 2*idWidth f+3≤clockWidth f by unfold clockWidth; omega)
  exact Nat.lt_of_lt_of_le h m

theorem gateLow_fit (f : Input) (k : Nat) (b : Bool) : gateLow f k b<2^(lowWidth f) := by
  have hh := top_lt (dataWidth f)
  unfold gateLow; split
  · exact low_fit f (s:=_) (r:=0) (by omega) (by decide)
  · exact Nat.two_pow_pos _

theorem bound_fit (f : Input) (a : Card) (b : Bool) : bound f b a<2^(depth f) := by
  cases a with
  | gate k =>
    simp only [bound]; split
    · have h := top_lt (depth f); split <;> omega
    · exact block_fit (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (top_lt _)) (gateLow_fit _ _ _)
  | clause j =>
    have p := mask_fit f j
    have hh : 2<2^(clockWidth f) := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤clockWidth f by unfold clockWidth; omega); omega
    exact block_fit hh (low_fit f p (by cases b <;> decide))
  | var i u =>
    apply block_fit (varmask_fit _ _)
    cases h : allQ f i <;> cases b <;> cases u <;> simp only [h,Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true,decide_true] <;>
      first | exact low_fit f (s:=sign f i _) (r:=0) (word_fit _ _ _) (by decide)
            | unfold lowWidth; rw [Nat.pow_add]; have := Nat.two_pow_pos (dataWidth f); have := end_fit f i; unfold dataWidth at *; rw [Nat.pow_add] at * <;> omega

end UnaryGarden.Compiler
