import UnaryCover
import UnaryRounds

/-! Literal masks for a matrix of width-three clauses. A clause is a list of
one slot per variable, containing its sign if that variable occurs. -/
namespace UnaryGarden.Words
open Cover

abbrev Lit := Nat × Bool
def Sat (r : Row) (l : Lit) := (r[l.1]?.getD false == l.2)
def InClause (c : Request) (l : Lit) := c[l.1]? = some (some l.2)
def opposite (v : Option Bool) := v.map (!·)
def request (c : Request) (l : Lit) := (c.map opposite).set l.1 (some l.2)

private theorem fixed_flip (c : Request) : fixed (c.map opposite)=fixed c := by
  induction c with
  | nil => rfl
  | cons a c ih => cases a <;> simp [fixed,opposite,ih]

private theorem fixed_set (c : Request) (i : Nat) (b : Bool) :
    fixed (c.set i (some b)) ≤ fixed c+1 := by
  induction c generalizing i with
  | nil => simp [fixed]
  | cons a c ih => cases i with
    | zero => cases a <;> simp [fixed]
    | succ i => have hh := ih i; cases a <;> simp [fixed] <;> omega

private theorem matched {r : Row} {q : Request} (len : q.length≤r.length) (ok : 0<weight r q)
    {i : Nat} {b : Bool} (here : q[i]?=some (some b)) : r[i]?=some b := by
  induction r generalizing i q with
  | nil => have hh : q=[] := List.length_eq_zero_iff.1 (by simpa using len); simp [hh] at here
  | cons a r ih =>
    cases q with
    | nil => simp at here
    | cons v q =>
      have sz : q.length ≤ r.length := by simpa using len
      cases v with
      | none =>
        cases i with
        | zero => simp at here
        | succ i => exact ih sz ok here
      | some b' =>
        have eq : a=b' := by by_cases h : a=b'; exact h; simp [weight,h] at ok
        subst b'
        have ok' : 0<weight r q := by simpa [weight] using ok
        cases i with
        | zero => simpa using here
        | succ i => exact ih sz ok' here

def requests (n : Nat) (cs : List Request) :=
  (List.range n).flatMap fun i => [false,true].flatMap fun b => cs.map (fun c => request c (i,b))

private theorem req_mem {n cs c l} (hi : l.1<n) (hc : c∈cs) : request c l ∈ requests n cs := by
  rcases l with ⟨i,b⟩
  exact List.mem_flatMap.2 ⟨i,List.mem_range.2 hi,List.mem_flatMap.2
    ⟨b,by cases b <;> simp,List.mem_map.2 ⟨c,hc,rfl⟩⟩⟩

private theorem requests_narrow (n : Nat) {cs : List Request} (h : ∀ c∈cs,fixed c≤3) :
    Narrow (requests n cs) := by
  intro q hq
  obtain ⟨i,_,hb⟩ := List.mem_flatMap.1 hq
  obtain ⟨b,_,hc⟩ := List.mem_flatMap.1 hb
  obtain ⟨c,mem,rfl⟩ := List.mem_map.1 hc
  have hh := fixed_set (c.map opposite) i b
  rw [fixed_flip] at hh
  have hc := h c mem
  change fixed ((c.map opposite).set i (some b)) ≤ 4
  omega

theorem witness {n : Nat} {cs : List Request}
    (short : ∀ c∈cs, fixed c≤3) (size : ∀ c∈cs,c.length=n)
    {l : Lit} (hi : l.1<n) {c : Request} (hc : c∈cs) (absent : ¬InClause c l) :
    ∃ r∈family n (requests n cs), Sat r l=true ∧ ∀ j, InClause c j → Sat r j=false := by
  have fam := family_correct n (requests n cs) (requests_narrow n short)
  obtain ⟨r,hr,hweight⟩ := fam.2.2 (request c l) (req_mem hi hc)
  have len : (request c l).length ≤ r.length := by simp [request,fam.2.1 r hr,size c hc]
  have read := @matched r (request c l) len hweight
  have atL := read (i:=l.1) (b:=l.2) (by simp [request,List.getElem?_set_self (by simpa [size c hc] using hi : l.1<(c.map opposite).length)])
  refine ⟨r,hr,by simp [Sat,atL],?_⟩
  intro j hj
  change c[j.1]?=some (some j.2) at hj
  by_cases he : l.1=j.1
  · have ne : l.2≠j.2 := fun eq => absent (by simpa [InClause,he,eq] using hj)
    simp [Sat,←he,atL,ne]
  · have bit := read (i:=j.1) (b:=!j.2) (by simp [request,List.getElem?_set_ne he,hj,opposite])
    simp [Sat,bit]

/-- The positive sign receives a fresh leading bit. Bit zero is reserved. -/
def digits (l : Lit) : List Row → Nat
  | [] => l.2.toNat
  | r::rs => 2*digits l rs + (Sat r l).toNat

def word (rs : List Row) (l : Lit) := 2*digits l rs

def union (ws : List Nat) := ws.foldr (· ||| ·) 0

private theorem bool_nat (b : Bool) : b.toNat≤1 := by cases b <;> decide
private theorem digits_bit {l : Lit} {rs : List Row} {i : Nat} {r : Row} (hit : rs[i]?=some r) :
    (digits l rs).testBit i = Sat r l := by
  induction rs generalizing i with
  | nil => simp at hit
  | cons a rs ih =>
    cases i with
    | zero =>
      have eq : a=r := by simpa using hit
      subst r
      cases e : Sat a l <;> simp [digits,e,Nat.testBit_zero]
    | succ i =>
      have half : (2*digits l rs + (Sat a l).toNat)/2=digits l rs := by have := bool_nat (Sat a l); omega
      simp only [digits,Nat.testBit_succ,half]
      exact ih hit

private theorem word_bit {l : Lit} {rs : List Row} {i : Nat} {r : Row} (hit : rs[i]?=some r) :
    (word rs l).testBit (i+1) = Sat r l := by
  rw [Nat.testBit_succ]
  have half : word rs l/2=digits l rs := by unfold word; omega
  rw [half]; exact digits_bit hit

theorem union_bit (ws : List Nat) (i : Nat) :
    (union ws).testBit i=true ↔ ∃ m∈ws,m.testBit i=true := by
  induction ws with
  | nil => simp [union]
  | cons a ws ih =>
    change (a ||| union ws).testBit i=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (ha|⟨b,hb,bit⟩)
      · exact ⟨a,.head _,ha⟩
      · exact ⟨b,.tail _ hb,bit⟩
    · rintro ⟨b,hb,bit⟩; rcases List.mem_cons.1 hb with rfl|hh
      · exact Or.inl bit
      · exact Or.inr ⟨b,hh,bit⟩

def clauseLits (n : Nat) (c : Request) := (List.range n).filterMap (fun i =>
  (c[i]?.join).map (fun s => (i,s)))

theorem clauseLits_mem {i : Nat} {b : Bool} {c : Request} (hc : c.length=n) :
    (i,b)∈clauseLits n c ↔ InClause c (i,b) := by
  change _ ↔ c[i]?=some (some b)
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_filterMap.1 mem
    cases he : c[j]? with
    | none => simp [he] at eq
    | some v =>
      cases v with
      | none => simp [he] at eq
      | some sign =>
        have hh : j=i ∧ sign=b := by simpa [he] using eq
        simpa [←hh.1,←hh.2] using he
  · intro h
    have hi : i<n := by
      by_cases he : i<n; exact he
      have z := List.getElem?_eq_none (l:=c) (i:=i) (by omega)
      simp [z] at h
    exact List.mem_filterMap.2 ⟨i,List.mem_range.2 hi,by simp [h]⟩

def allowed (n : Nat) (rs : List Row) (c : Request) :=
  union ((clauseLits n c).map (word rs))

theorem membership {n : Nat} {cs : List Request}
    (short : ∀ c∈cs,fixed c≤3) (size : ∀ c∈cs,c.length=n)
    {l : Lit} (hi : l.1<n) {c : Request} (hc : c∈cs) :
    let rs := family n (requests n cs)
    word rs l &&& allowed n rs c = word rs l ↔ InClause c l := by
  let rs := family n (requests n cs)
  change word rs l &&& allowed n rs c = word rs l ↔ _
  have mem : ∀ j : Lit, j∈clauseLits n c ↔ InClause c j := fun ⟨_,_⟩ => clauseLits_mem (size c hc)
  constructor
  · intro sub
    apply Classical.byContradiction
    intro absent
    obtain ⟨r,hr,yes,no⟩ := witness short size hi hc absent
    obtain ⟨i,atI⟩ := List.getElem?_of_mem (show r∈rs from hr)
    have wl := word_bit (l:=l) atI
    have bit := congrArg (fun a : Nat => a.testBit (i+1)) sub
    simp only [Nat.testBit_and,wl,yes,Bool.true_and] at bit
    obtain ⟨v,hv,set⟩ := (union_bit _ _).1 bit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hv
    rw [word_bit atI,no j ((mem j).1 hj)] at set
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : (word rs l).testBit i with
    | false => simp [e]
    | true =>
      have u := (union_bit ((clauseLits n c).map (word rs)) i).2
        ⟨_,List.mem_map.2 ⟨l,(mem l).2 h,rfl⟩,e⟩
      simp [e,allowed,u]

theorem word_size (rs : List Row) (l : Lit) : word rs l < 2^(rs.length+2) := by
  have small : digits l rs < 2^(rs.length+1) := by
    induction rs with
    | nil => simp [digits]; have := bool_nat l.2; omega
    | cons r rs ih =>
      simp only [digits,List.length_cons]
      rw [Nat.pow_succ _ (rs.length+1)]
      have := bool_nat (Sat r l); omega
  unfold word; rw [Nat.pow_succ _ (rs.length+1)]; omega

theorem even_word (rs : List Row) (l : Lit) : word rs l % 2=0 := by
  unfold word; omega

theorem signs_disjoint (rs : List Row) (i : Nat) :
    word rs (i,true) &&& word rs (i,false)=0 := by
  have data : digits (i,true) rs &&& digits (i,false) rs=0 := by
    induction rs with
    | nil => simp [digits]
    | cons r rs ih =>
      have h (l : Lit) : digits l (r::rs)/2=digits l rs := by
        simp only [digits]; have := bool_nat (Sat r l); omega
      have hi : (digits (i,true) (r::rs) &&& digits (i,false) (r::rs))/2=0 := by
        rw [Nat.and_div_two,h,h,ih]
      have lo := Nat.and_mod_two_eq_one (a:=digits (i,true) (r::rs)) (b:=digits (i,false) (r::rs))
      have notBoth : ¬ (digits (i,true) (r::rs)%2=1 ∧ digits (i,false) (r::rs)%2=1) := by
        cases hv : r[i]?.getD false <;> simp [digits,Sat,hv]
      omega
  unfold word
  have f (x : Nat) : 2*x/2=x := by omega
  have hi : (2*digits (i,true) rs &&& 2*digits (i,false) rs)/2=0 := by rw [Nat.and_div_two,f,f,data]
  have lo := Nat.and_mod_two_eq_one (a:=2*digits (i,true) rs) (b:=2*digits (i,false) rs)
  omega

theorem positive_larger (rs : List Row) (i : Nat) : word rs (i,false)<word rs (i,true) := by
  have h : digits (i,false) rs < digits (i,true) rs := by
    induction rs with
    | nil => exact Nat.zero_lt_one
    | cons r rs ih =>
      simp only [digits]; have := bool_nat (Sat r (i,false)); omega
  unfold word; omega


theorem request_count (n : Nat) (cs : List Request) :
    (requests n cs).length = n*(2*cs.length) := by
  have h (is : List Nat) : (is.flatMap (fun i => [false,true].flatMap
      (fun b => cs.map (fun c => request c (i,b))))).length = is.length*(2*cs.length) := by
    induction is with
    | nil => simp
    | cons a as ih => simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_append,List.length_map,List.length_cons,Nat.succ_mul] at *; omega
  simpa [requests] using h (List.range n)

/-- A bound on the unary value of a literal word, as a polynomial in the
number of variables and clauses, including the empty request matrix. -/
theorem polynomial_word_bound (n : Nat) (cs : List Request) (l : Lit) :
    word (family n (requests n cs)) l < 4*(2*(n*(2*cs.length)+1))^16 := by
  let qs := requests n cs
  let m := qs.length
  have rowsize : (family n qs).length=16*(m.log2+1) := (row_lengths _ _ _).1
  have w := word_size (family n qs) l
  rw [rowsize,Nat.pow_add,Nat.mul_comm 16,Nat.pow_mul] at w
  have h : 2^(m.log2+1) ≤ 2*(m+1) := by
    by_cases z : m=0
    · simp [z]
    · have k := Nat.log2_self_le z; rw [Nat.pow_succ]; omega
  have p := Nat.pow_le_pow_left h 16
  have result : word (family n qs) l < 4*(2*(m+1))^16 := by omega
  simpa only [qs,m,request_count] using result

end UnaryGarden.Words
