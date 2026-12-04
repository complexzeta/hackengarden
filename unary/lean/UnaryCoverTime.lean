import UnarySize

/-! Costed construction of the separating rows. A tick pays for a scalar word
operation, cell access or allocation. Append, set, table reads and all variable
length traversals are charged by the number of list cells that they can visit. -/
namespace UnaryGarden.Cost
open Compiler Cover Words Hackengarden

def weightT : Row → Request → Work Nat
  | [],_ | _::_,[] => ⟨1,2⟩
  | b::bs,q::qs =>
    match q with
    | none => let z := weightT bs qs; ⟨z.value,z.ticks+4⟩
    | some a => if b=a then let z := weightT bs qs; ⟨2*z.value,z.ticks+6⟩ else ⟨0,5⟩

theorem weight_time (bs : Row) (q : Request) :
    (weightT bs q).value=weight bs q ∧ (weightT bs q).ticks≤6*bs.length+2 := by
  induction bs generalizing q with
  | nil => simp [weightT,weight]
  | cons b bs ih =>
    cases q with
    | nil => simp [weightT,weight]
    | cons a qs => have h := ih qs; cases a with
      | none => simp only [weightT,weight,h.1,true_and,List.length_cons]; omega
      | some a => by_cases e : b=a <;> simp [weightT,weight,e,h.1] <;> omega

def totalT (r : Row) : List Request → Work Nat
  | [] => ⟨0,1⟩
  | q::qs => let v := weightT r q; let z := totalT r qs; ⟨v.value+z.value,v.ticks+z.ticks+3⟩

theorem total_time (r : Row) (qs : List Request) : (totalT r qs).value=total r qs ∧
    (totalT r qs).ticks≤1+qs.length*(6*r.length+5) := by
  induction qs with
  | nil => simp [totalT,total]
  | cons a as ih => have h := weight_time r a; simp only [totalT,total,ih.1,h.1,Nat.succ_mul as.length,List.length_cons,true_and]; omega

def chooseT (qs : List Request) (r : Row) : Nat → Work Row
  | 0 => ⟨r,1⟩
  | k+1 =>
    let t := r++[true]; let e := r++[false]
    let a := totalT t qs; let b := totalT e qs
    let z := chooseT qs (if a.value≥b.value then t else e) k
    ⟨z.value,a.ticks+b.ticks+z.ticks+6*r.length+10⟩

def chooseStep (N : Nat) := 2*(1+N*(6*N+5))+6*N+10

theorem choose_time {N : Nat} (qs : List Request) (qsFit : qs.length≤N) (r : Row) (k : Nat)
    (small : r.length+k≤N) : (chooseT qs r k).value=choose qs r k ∧
      (chooseT qs r k).ticks≤1+k*chooseStep N := by
  induction k generalizing r with
  | zero => simp [chooseT,choose]
  | succ k ih =>
    have localBound (b : Bool) := total_time (r++[b]) qs
    have afford (b : Bool) : (totalT (r++[b]) qs).ticks≤1+N*(6*N+5) := by
      have h := (localBound b).2
      have mul := Nat.mul_le_mul qsFit (show 6*(r++[b]).length+5≤6*N+5 by simp; omega)
      omega
    have left := afford true; have right := afford false
    simp only [chooseT,choose,(localBound _).1]
    split <;> (rename_i cond; first | have h := ih (r++[true]) (by simp; omega); rw [h.1] | have h := ih (r++[false]) (by simp; omega); rw [h.1]) <;>
      simp only [true_and,Nat.succ_mul] <;> unfold chooseStep at * <;> omega

def missedT (r : Row) : List Request → Work (List Request)
  | [] => ⟨[],1⟩
  | q::qs => let w := weightT r q; let z := missedT r qs
             ⟨if w.value=0 then q::z.value else z.value,w.ticks+z.ticks+4⟩

theorem missed_time (r : Row) (qs : List Request) : (missedT r qs).value=missed r qs ∧
    (missedT r qs).ticks≤1+qs.length*(6*r.length+6) := by
  induction qs with
  | nil => simp [missedT,missed]
  | cons a as ih =>
    have h := weight_time r a
    constructor
    · by_cases e : weight r a=0 <;> simp [missedT,missed,ih.1,h.1,e]
    · simp only [missedT,List.length_cons,Nat.succ_mul as.length]; omega

def rowsT (n : Nat) : Nat → List Request → Work (List Row)
  | 0,_ => ⟨[],1⟩
  | k+1,qs =>
    let r := chooseT qs [] n
    let s := missedT r.value qs
    let z := rowsT n k s.value
    ⟨r.value::z.value,r.ticks+s.ticks+z.ticks+4⟩

def rowStep (N : Nat) := 1+N*chooseStep N+(1+N*(6*N+6))+4

theorem rows_time {N : Nat} (n k : Nat) (hn : n≤N) (qs : List Request) (small : qs.length≤N) :
    (rowsT n k qs).value=Cover.rows n k qs ∧ (rowsT n k qs).ticks≤1+k*rowStep N := by
  induction k generalizing qs with
  | zero => simp [rowsT,Cover.rows]
  | succ k ih =>
    have head := choose_time qs small [] n (by simpa using hn)
    have len : (choose qs [] n).length=n := by simpa using (choose_spec n qs []).1
    have tail := missed_time (choose qs [] n) qs
    have shorter : (missed (choose qs [] n) qs).length≤N := Nat.le_trans (List.length_filter_le _ _) small
    have h := ih _ shorter
    have c := Nat.mul_le_mul_right (chooseStep N) hn
    have m := Nat.mul_le_mul small (show 6*(choose qs [] n).length+6≤6*N+6 by omega)
    simp only [rowsT,Cover.rows,head.1,tail.1,h.1,true_and,Nat.succ_mul]
    unfold rowStep at *; omega

/-- Each request copies/flips one dense clause and overwrites one coordinate.
The outer pass concatenates two lists of clauses per variable. -/
def requestsT (n : Nat) (cs : List Request) : Work (List Request) :=
  let one (i : Nat) (b : Bool) := visitMap (fun c : Request => (⟨request c (i,b),8*c.length+5⟩ : Work Request)) cs
  let rec assemble : List Nat → Work (List Request)
    | [] => ⟨[],1⟩
    | i::is =>
      let a := one i false; let b := one i true; let z := assemble is
      ⟨a.value++b.value++z.value,a.ticks+b.ticks+z.ticks+8*cs.length+8⟩
  let w := assemble (List.range n)
  ⟨w.value,w.ticks+4*n+2⟩

def requestStep (N : Nat) := 2*(1+N*(8*N+8))+8*N+8

theorem requests_time {N : Nat} (n : Nat) (cs : List Request) (hc : cs.length≤N)
    (sz : ∀ c∈cs,c.length≤N) : (requestsT n cs).value=requests n cs ∧
      (requestsT n cs).ticks≤1+n*requestStep N+4*n+2 := by
  let cb (i : Nat) (b : Bool) (c : Request) : Work Request := ⟨request c (i,b),8*c.length+5⟩
  have one (i : Nat) (b : Bool) := visit_map cs (cb i b) (c:=8*N+5) (by intro c h; have := sz c h; dsimp [cb]; omega)
  have cap := Nat.mul_le_mul_right (8*N+8) hc
  have loop (is : List Nat) :
      (requestsT.assemble cs (fun i b => visitMap (cb i b) cs) is).value=is.flatMap (fun i => [false,true].flatMap (fun b => cs.map (fun c => request c (i,b)))) ∧
      (requestsT.assemble cs (fun i b => visitMap (cb i b) cs) is).ticks≤1+is.length*requestStep N := by
    induction is with
    | nil => simp [requestsT.assemble]
    | cons i is ih =>
      have a := one i false; have b := one i true

      have aa := a.2; have bb := b.2; change _≤1+cs.length*(8*N+8) at aa bb
      constructor
      · simp [requestsT.assemble,List.flatMap_cons,a.1,b.1,ih.1,List.append_assoc,cb]
      · simp only [requestsT.assemble,List.length_cons,Nat.succ_mul]; unfold requestStep at *; omega
  have t := loop (List.range n)
  constructor
  · exact t.1
  · change (requestsT.assemble cs (fun i b => visitMap (cb i b) cs) (List.range n)).ticks+4*n+2≤_
    have eq : (List.range n).length=n := List.length_range
    rw [eq] at t
    omega
end UnaryGarden.Cost
