import UnaryCertificates
import UnarySpace

namespace UnaryGarden.Space
open NormalGarden SuitedGame

/-- Enumerate one kind of cut. For each chosen component, k a is the number
of permitted remnants. Duplicated components may give duplicated children. -/
def cuts (xs : List Nat) (k : Nat→Nat) (build : List Nat→Nat→Position) :=
  (Cert.picks xs).flatMap fun z => (List.range (k z.1)).map (build z.2)

theorem mem_cuts (xs : List Nat) (k : Nat→Nat) (build : List Nat→Nat→Position) (t : Position) :
    t∈cuts xs k build ↔ ∃ a rs v,Pick a xs rs ∧ v<k a ∧ build rs v=t := by
  constructor
  · intro h
    obtain ⟨⟨a,rs⟩,p,mem⟩ := List.mem_flatMap.1 h
    obtain ⟨v,hv,e⟩ := List.mem_map.1 mem
    exact ⟨a,rs,v,Cert.picks_iff.1 p,List.mem_range.1 hv,e⟩
  · rintro ⟨a,rs,v,p,lt,rfl⟩
    exact List.mem_flatMap.2 ⟨(a,rs),Cert.picks_iff.2 p,List.mem_map.2 ⟨v,List.mem_range.2 lt,rfl⟩⟩

def children (s : Position) :=
  cuts s.heaps id (fun rs v => ⟨s.own,s.opposite,v::rs⟩) ++
  cuts s.opposite (·+1) (fun rs v => ⟨s.own,rs,v::s.heaps⟩) ++
  cuts s.own (·+2) (fun rs v => ⟨rs,s.opposite,v::s.heaps⟩)

theorem children_spec (s t : Position) : t∈children s ↔ Move s t := by
  cases s with
  | mk red blue heaps =>
    simp only [children,List.mem_append,mem_cuts]
    constructor
    · rintro ((⟨a,rs,v,p,lt,rfl⟩|⟨a,rs,v,p,lt,rfl⟩)|⟨a,rs,v,p,lt,rfl⟩)
      · exact .bare p lt
      · exact .opponent p (by omega)
      · exact .owned p (by omega)
    · intro h; cases h with
      | bare p lt => exact Or.inl (Or.inl ⟨_,_,_,p,lt,rfl⟩)
      | opponent p lt => exact Or.inl (Or.inr ⟨_,_,_,p,by omega,rfl⟩)
      | owned p lt => exact Or.inr ⟨_,_,_,p,by omega,rfl⟩

theorem cuts_length (xs : List Nat) (k : Nat→Nat) (build : List Nat→Nat→Position) :
    (cuts xs k build).length=(xs.map k).sum := by
  have face (as : List (Nat × List Nat)) :
      (as.flatMap fun z => (List.range (k z.1)).map (build z.2)).length=(as.map (fun z => k z.1)).sum := by
    induction as <;> simp_all
  rw [cuts,face]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Cert.picks,List.map_map,Function.comp_def] at *; exact ih

theorem children_bound (s : Position) : (children s).length≤edges s := by
  have plus (xs : List Nat) (k : Nat) : (xs.map (·+k)).sum=xs.sum+xs.length*k := by
    induction xs with
    | nil => simp
    | cons a as ih => simp [ih,Nat.succ_mul]; omega
  simp [children,edges,cuts_length,plus]; omega

def search : Nat → Position → Bool
  | 0,_ => false
  | k+1,s => (children s).any (fun t => !search k t)

theorem search_correct (k : Nat) (s : Position) (fuel : edges s≤k) :
    search k s=true ↔ Win s := by
  induction k generalizing s with
  | zero =>
    simp only [search,Bool.false_eq_true,false_iff]
    rw [win_iff s]
    rintro ⟨t,m,_⟩; have := (move_size m).1; omega
  | succ k ih =>
    rw [win_iff]; simp only [search,List.any_eq_true,Bool.not_eq_true']
    constructor
    · rintro ⟨t,mem,lost⟩
      have m := (children_spec _ _).1 mem
      have ht := (move_size m).1
      exact ⟨t,m,fun h => by have yes := (ih t (by omega)).2 h; simp_all⟩
    · rintro ⟨t,m,lost⟩
      have ht := (move_size m).1
      refine ⟨t,(children_spec _ _).2 m,?_⟩
      cases e : search k t
      · rfl
      · exact False.elim (lost ((ih t (by omega)).1 e))

/-- Allow room even for retaining every child position at each active frame.
The fuel, iterator and list bookkeeping fit with constant-factor overhead. -/
def frameSize (s : Position) := unarySize s + ((children s).map unarySize).sum

theorem local_space (s : Position) : frameSize s≤(unarySize s+1)*unarySize s := by
  have sum_le (xs : List Position) (h : ∀ t∈xs,unarySize t≤unarySize s) :
      (xs.map unarySize).sum≤xs.length*unarySize s := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have hh := h a (.head _); have ht := ih (fun x hx => h x (.tail _ hx))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have b := sum_le (children s) (by intro t ht; have h := move_size ((children_spec _ _).1 ht); unfold unarySize; omega)
  have e := children_bound s
  have bound := Nat.mul_le_mul_right (unarySize s) (show (children s).length≤unarySize s by unfold unarySize; omega)
  unfold frameSize; rw [Nat.succ_mul]; omega

theorem full_stack (s : Position) (ts : List Position) (path : Descends s ts) :
    frameSize s+(ts.map frameSize).sum ≤ (unarySize s+1)^3 := by
  let B := (unarySize s+1)*unarySize s
  have each (x : Position) (rs : List Position) (p : Descends x rs) (le : unarySize x≤unarySize s) :
      (rs.map frameSize).sum≤rs.length*B := by
    induction p with
    | stop => simp
    | @step a b rest m _ ih =>
      have d := move_size m
      have lb : unarySize b≤unarySize a := by unfold unarySize; omega
      have h := Nat.le_trans lb le
      have bb : frameSize b≤B := Nat.le_trans (local_space b) (Nat.mul_le_mul (Nat.add_le_add_right h 1) h)
      have ht := ih h
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have all := each s ts path (Nat.le_refl _)
  have b : frameSize s≤B := local_space s
  have len := (branch_bound path).1
  have bnd : ts.length+1≤unarySize s+1 := by unfold unarySize; omega
  have mul := Nat.mul_le_mul_right B bnd
  have final := Nat.mul_le_mul_left ((unarySize s+1)*(unarySize s+1)) (Nat.le_succ (unarySize s))
  rw [Nat.succ_mul] at mul
  change _≤(unarySize s+1)^3
  rw [show (unarySize s+1)^3=((unarySize s+1)*(unarySize s+1))*(unarySize s+1) by simp [Nat.pow_succ]]
  calc
    _ ≤ (unarySize s+1)*B := by omega
    _ = ((unarySize s+1)*(unarySize s+1))*unarySize s := (Nat.mul_assoc ..).symm
    _ ≤ _ := final

end UnaryGarden.Space
