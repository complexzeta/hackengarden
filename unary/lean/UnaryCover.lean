import Std

/-! Deterministic construction of short separating families for clause requests.
A request has one entry per variable. The entry none leaves that bit free.
The number of fixed entries is at most four. -/
namespace UnaryGarden.Cover

abbrev Request := List (Option Bool)
abbrev Row := List Bool

def fixed : Request → Nat
  | [] => 0
  | none::q => fixed q
  | some _::q => fixed q + 1

/-- A partial row contributes zero after a conflict, and doubles its
contribution on each prescribed bit that it matches. -/
def weight : Row → Request → Nat
  | [], _ => 1
  | _::_, [] => 1
  | _::bs, none::qs => weight bs qs
  | b::bs, some a::qs => if b=a then 2*weight bs qs else 0

def total (bs : Row) : List Request → Nat
  | [] => 0
  | q::qs => weight bs q + total bs qs

theorem split_weight (bs : Row) (q : Request) :
    weight (bs++[true]) q + weight (bs++[false]) q = 2*weight bs q := by
  induction bs generalizing q with
  | nil => cases q with
           | nil => decide
           | cons a q => cases a with
                         | none => rfl
                         | some a => cases a <;> rfl
  | cons b bs ih =>
    cases q with
    | nil => rfl
    | cons a q =>
      cases a with
      | none => exact ih q
      | some a => have hh := ih q; by_cases h : b=a <;> simp [weight,h] <;> omega

theorem split_total (bs : Row) (qs : List Request) :
    total (bs++[true]) qs + total (bs++[false]) qs = 2*total bs qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => have h := split_weight bs q; simp only [total]; omega

theorem bound_weight (bs : Row) (q : Request) : weight bs q ≤ 2^(fixed q) := by
  induction bs generalizing q with
  | nil => exact Nat.two_pow_pos _
  | cons b bs ih =>
    cases q with
    | nil => exact Nat.le_refl 1
    | cons a q =>
      cases a with
      | none => exact ih q
      | some a => have h := ih q; by_cases he : b=a <;> simp [weight,fixed,he,Nat.pow_succ] <;> omega

def choose (qs : List Request) (bs : Row) : Nat → Row
  | 0 => bs
  | n+1 =>
    let t := bs++[true]
    let f := bs++[false]
    choose qs (if total t qs ≥ total f qs then t else f) n

theorem choose_spec (n : Nat) (qs : List Request) (bs : Row) :
    (choose qs bs n).length = bs.length+n ∧ total bs qs ≤ total (choose qs bs n) qs := by
  induction n generalizing bs with
  | zero => exact ⟨by simp [choose],Nat.le_refl _⟩
  | succ n ih =>
    have split := split_total bs qs
    simp only [choose]
    split
    next h => have hi := ih (bs++[true]); simp only [List.length_append,List.length_cons,List.length_nil] at hi; omega
    next h => have hi := ih (bs++[false]); simp only [List.length_append,List.length_cons,List.length_nil] at hi; omega

def missed (bs : Row) (qs : List Request) := qs.filter (fun q => weight bs q = 0)
def Narrow (qs : List Request) := ∀ q∈qs, fixed q ≤ 4

private theorem total_bound (bs : Row) (qs : List Request) (h : Narrow qs) :
    total bs qs + 16*(missed bs qs).length ≤ 16*qs.length := by
  induction qs with
  | nil => simp [total,missed]
  | cons q qs ih =>
    have hh := ih (fun t ht => h t (.tail _ ht))
    have small := bound_weight bs q
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (h q (.head _))
    have lim : 2^4=16 := by decide
    by_cases hz : weight bs q=0 <;> simp [total,missed,hz] at * <;> omega

private theorem empty_total (qs : List Request) : total [] qs = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [total,weight,ih,Nat.add_comm]

/-- Recompute a greedy assignment for the surviving requests each time. -/
def rows (n : Nat) : Nat → List Request → List Row
  | 0, _ => []
  | k+1, qs =>
    let r := choose qs [] n
    r :: rows n k (missed r qs)

def leftover (n : Nat) : Nat → List Request → List Request
  | 0, qs => qs
  | k+1, qs =>
    let r := choose qs [] n
    leftover n k (missed r qs)

private theorem missed_narrow {qs : List Request} (h : Narrow qs) (r : Row) : Narrow (missed r qs) :=
  fun q hq => h q (List.mem_filter.1 hq).1

private theorem contraction (n : Nat) (qs : List Request) (h : Narrow qs) :
    16*(missed (choose qs [] n) qs).length + qs.length ≤ 16*qs.length := by
  have a := (choose_spec n qs []).2
  rw [empty_total] at a
  have b := total_bound (choose qs [] n) qs h
  omega

private theorem spent (n k : Nat) (qs : List Request) (h : Narrow qs) :
    k*(leftover n k qs).length + 16*(leftover n k qs).length ≤ 16*qs.length ∧
    (leftover n k qs).length ≤ qs.length := by
  induction k generalizing qs with
  | zero => simp [leftover]
  | succ k ih =>
    let r := choose qs [] n
    let rest := missed r qs
    have hh := ih rest (missed_narrow h r)
    have cc := contraction n qs h
    change 16*rest.length + qs.length ≤ 16*qs.length at cc
    change (k+1)*(leftover n k rest).length + 16*(leftover n k rest).length ≤ 16*qs.length ∧ _
    simp only [Nat.succ_mul]
    change _ ∧ (leftover n k rest).length ≤ qs.length
    omega

theorem halve (n : Nat) (qs : List Request) (h : Narrow qs) :
    2*(leftover n 16 qs).length ≤ qs.length := by have hh := spent n 16 qs h; omega

private theorem left_add (n a b : Nat) (qs : List Request) :
    leftover n (a+b) qs = leftover n b (leftover n a qs) := by
  induction a generalizing qs with
  | zero => simp [leftover]
  | succ a ih => rw [Nat.succ_add]; exact ih _

private theorem left_narrow (n k : Nat) (qs : List Request) (h : Narrow qs) :
    Narrow (leftover n k qs) := by
  induction k generalizing qs with
  | zero => exact h
  | succ k ih => exact ih _ (missed_narrow h _)

theorem log_cover (n k : Nat) (qs : List Request) (h : Narrow qs) (bound : qs.length<2^k) :
    leftover n (16*k) qs = [] := by
  induction k generalizing qs with
  | zero => exact List.length_eq_zero_iff.1 (by simpa using bound)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,left_add]
    apply ih _ (left_narrow _ _ _ h)
    have hh := halve n qs h
    rw [Nat.pow_succ] at bound
    omega

theorem missed_iff (n k : Nat) (qs : List Request) (q : Request) :
    q∈leftover n k qs ↔ q∈qs ∧ ∀ r∈rows n k qs, weight r q=0 := by
  induction k generalizing qs with
  | zero => simp [rows,leftover]
  | succ k ih => simp [leftover,rows,ih,missed,and_assoc]

theorem row_lengths (n k : Nat) (qs : List Request) :
    (rows n k qs).length=k ∧ ∀ r∈rows n k qs, r.length=n := by
  induction k generalizing qs with
  | zero => simp [rows]
  | succ k ih =>
    have head := (choose_spec n qs []).1
    have tail := ih (missed (choose qs [] n) qs)
    simp [rows,tail.1,head]
    exact tail.2

/-- At most 16*(floor(log2(number of requests))+1) deterministic rows cover
all the requests. For a full-length row, positive weight means every specified bit matches. -/
def family (n : Nat) (qs : List Request) := rows n (16*(qs.length.log2+1)) qs

theorem family_correct (n : Nat) (qs : List Request) (h : Narrow qs) :
    (family n qs).length = 16*(qs.length.log2+1) ∧
    (∀ r∈family n qs, r.length=n) ∧ ∀ q∈qs, ∃ r∈family n qs, 0<weight r q := by
  obtain ⟨len,shape⟩ := row_lengths n (16*(qs.length.log2+1)) qs
  refine ⟨len,shape,?_⟩
  intro q hq
  have gone := log_cover n (qs.length.log2+1) qs h (Nat.lt_log2_self)
  apply Classical.byContradiction
  intro hn
  have bad := (missed_iff n (16*(qs.length.log2+1)) qs q).2 ⟨hq,fun r hr => by
    have neg : ¬ 0<weight r q := fun good => hn ⟨r,hr,good⟩
    omega⟩
  rw [gone] at bad
  cases bad

end UnaryGarden.Cover
