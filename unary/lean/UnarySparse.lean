import UnaryReduction

namespace UnaryGarden.Source
open GardenQBF Cover Compiler Cost Hackengarden

/-- Convert a list of signed variable indices to a row in outermost-first order. -/
def dense (n : Nat) : Clause→Request
  | [] => List.replicate n none
  | l::ls => (dense n ls).set l.idx (some l.pos)

@[simp] theorem dense_len (n : Nat) (c : Clause) : (dense n c).length=n := by
  induction c <;> simp_all [dense]

private theorem set_fixed (q : Request) (i : Nat) (b : Bool) : fixed (q.set i (some b))≤fixed q+1 := by
  induction q generalizing i with
  | nil => simp [fixed]
  | cons a q ih => cases i <;> cases a <;> simp [fixed] <;> first | exact ih _ | have := ih 0; omega | (apply Nat.add_le_add_right; exact ih _)

theorem dense_width (n : Nat) (c : Clause) : fixed (dense n c)≤c.length := by
  induction c with
  | nil =>
    have z (k : Nat) : fixed (List.replicate k none)=0 := by
      induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ,fixed] using ih
    simp [dense,z]
  | cons a c ih => have h := set_fixed (dense n c) a.idx a.pos; simp only [dense,List.length_cons]; omega

def normalize (q : SparseQ) (ne : q.flags≠[]) (short : ∀ c∈q.clauses,c.length≤3) : Compiler.Input where
  flags := q.flags.map (!·)
  cs := (liveRows q).map (dense q.flags.length)
  nonempty := by simpa using ne
  shape := by intro c hc; obtain ⟨a,_,rfl⟩ := List.mem_map.1 hc; simp
  short := by intro c hc; obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hc; exact Nat.le_trans (dense_width _ _) (short a (List.mem_filter.1 ha).1)

theorem dense_cell {n i : Nat} (hi : i<n) (b : Bool) (c : Clause)
    (consistent : ∀ l∈c, Lit.mk l.idx (!l.pos)∉c) :
    Words.InClause (dense n c) (i,b) ↔ Lit.mk i b∈c := by
  induction c with
  | nil => simp [dense,Words.InClause,List.getElem?_replicate,hi]
  | cons l c ih =>
    have tail := ih (fun z hz opp => consistent z (.tail _ hz) (.tail _ opp))
    cases l with
    | mk j s =>
      by_cases eq : j=i
      · subst j
        have no := consistent ⟨i,s⟩ (.head _)
        cases b <;> cases s <;> simp_all [dense,Words.InClause,List.getElem?_set_self (by simpa using hi : i<(dense n c).length)]
      · simpa [Words.InClause,dense,List.getElem?_set_ne eq,Ne.symm eq] using tail

theorem hit_iff (i : Nat) (r : Row) (c : Request) :
    Protocol.hit i r c ↔ ∃ j b,r[j]?=some b ∧ Words.InClause c (i+j,b) := by
  induction r generalizing i with
  | nil => simp [Protocol.hit]
  | cons b r ih =>
    rw [Protocol.hit,ih]
    constructor
    · rintro (now|⟨j,d,h,there⟩)
      · exact ⟨0,b,rfl,by simpa using now⟩
      · exact ⟨j+1,d,h,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using there⟩
    · rintro ⟨j,d,h,hit⟩
      cases j with
      | zero =>
        obtain rfl : b=d := by simpa using h
        exact Or.inl (by simpa using hit)
      | succ j => exact Or.inr ⟨j,d,h,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩

theorem matrix_correct (q : SparseQ) (r : Row) (len : r.length=q.flags.length) :
    (∀ c∈(liveRows q).map (dense q.flags.length),Protocol.hit 0 r c) ↔ Sat q.clauses (GardenQBF.value r) := by
  have yes (c : Clause) (ha : automatic q.flags.length c=true) : ∃ l∈c,GardenQBF.value r l.idx=l.pos := by
    obtain ⟨l,hl,out|opp⟩ := (show ∃ l∈c, (q.flags.length≤l.idx ∧ l.pos=false) ∨ Lit.mk l.idx (!l.pos)∈c by
      simpa only [automatic,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using ha)
    · exact ⟨l,hl,by simp [GardenQBF.value,List.getElem?_eq_none (l:=r) (by omega : r.length≤l.idx),out.2]⟩
    · by_cases h : GardenQBF.value r l.idx=l.pos
      · exact ⟨l,hl,h⟩
      · exact ⟨_,opp,by cases e : GardenQBF.value r l.idx <;> cases z : l.pos <;> simp_all⟩
  have witness (c : Clause) (clean : automatic q.flags.length c=false) :
      Protocol.hit 0 r (dense q.flags.length c) ↔ ∃ l∈c,GardenQBF.value r l.idx=l.pos := by
    have con (l : Lit) (hl : l∈c) (bad : Lit.mk l.idx (!l.pos)∈c) : False := by
      have y : automatic q.flags.length c=true := List.any_eq_true.2 ⟨l,hl,by simp [bad]⟩
      simp [clean] at y
    rw [hit_iff]; simp only [Nat.zero_add]
    constructor
    · rintro ⟨j,b,h,hit⟩
      have hj : j<q.flags.length := len ▸ (List.getElem?_eq_some_iff.mp h).1
      exact ⟨⟨j,b⟩,(dense_cell hj b c con).1 hit,by simp [GardenQBF.value,h]⟩
    · rintro ⟨l,hl,hit⟩
      have inRange : l.idx<r.length := by
        by_cases h : l.idx<r.length
        · exact h
        · have no := List.getElem?_eq_none (l:=r) (i:=l.idx) (by omega)
          have negative : l.pos=false := by simpa [GardenQBF.value,no] using hit.symm
          have y : automatic q.flags.length c=true := List.any_eq_true.2 ⟨l,hl,by simp [negative,show q.flags.length≤l.idx by omega]⟩
          simp [clean] at y
      refine ⟨l.idx,l.pos,?_,(dense_cell (by omega) l.pos c con).2 (by cases l; exact hl)⟩
      simpa [GardenQBF.value,List.getElem?_eq_getElem inRange] using congrArg some hit
  constructor
  · intro h c hc
    cases e : automatic q.flags.length c
    · exact (witness c e).1 (h _ (List.mem_map.2 ⟨_,List.mem_filter.2 ⟨hc,by simp [e]⟩,rfl⟩))
    · exact yes c e
  · intro h c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hc
    obtain ⟨mem,keep⟩ := List.mem_filter.1 ha
    exact (witness a (by simpa using keep)).2 (h a mem)

theorem prefix_correct (flags : List Bool) (i : Nat) (p : Row→Prop) :
    Protocol.truth (flags.map (!·)) i p ↔ single flags p := by
  induction flags generalizing i p with
  | nil => rfl
  | cons a fs ih =>
    cases a
    · exact forall_congr' (fun b => ih _ (fun r => p (b::r)))
    · exact exists_congr (fun b => ih _ (fun r => p (b::r)))

theorem source_correct (q : SparseQ) (ne short) :
    Protocol.trueMatrix (normalize q ne short).flags 0 (normalize q ne short).cs ↔ q.True := by
  rw [Protocol.trueMatrix,normalize,prefix_correct]
  exact single_congr (fun r len => matrix_correct q r len)

theorem from_boolean_formula (q : Formula) :
    ∃ f : Compiler.Input, (NormalGarden.Win (program f).value.position ↔ q.True) ∧
      NormalGarden.Win (GardenQBF.flip (program f).value.position) := by
  have ne : (toSparse q).flags≠[] := by
    intro eq; have h := (sparse_size q).1
    rw [eq,List.length_nil] at h
    have hs : 0<q.matrix.size := by cases q.matrix <;> simp [GardenQBF.Expr.size] <;> omega
    omega
  let f := normalize (toSparse q) ne (sparse_size q).2.2
  have h := unary_outcome_reduction f
  exact ⟨f,h.1.trans ((source_correct ..).trans (cnf_correct q).symm),h.2.1⟩

/-- Per clause the two scans for complementary literals take quadratic time
in clause width. The dense row allocates n cells and performs one list update
per literal. A sparse binary index is a word of at most the input bit length. -/
def normalizeRows (n : Nat) : CNF → Work (List Request)
  | [] => ⟨[],1⟩
  | c::cs =>
    let r := normalizeRows n cs
    let tests := 12*(c.length+1)*(c.length+1)
    if automatic n c then ⟨r.value,r.ticks+tests+4⟩ else
      ⟨dense n c::r.value,r.ticks+tests+4*(n+1)*(c.length+1)+8⟩

theorem normalize_rows_time (n : Nat) (cs : CNF) (small : ∀ c∈cs,c.length≤3) :
    (normalizeRows n cs).value=(cs.filter (fun c => !automatic n c)).map (dense n) ∧
    (normalizeRows n cs).ticks≤1+cs.length*(200+16*(n+1)) := by
  induction cs with
  | nil => simp [normalizeRows]
  | cons c cs ih =>
    have h := ih (fun a ha => small a (.tail _ ha))
    have l := small c (.head _)
    have a := Nat.mul_le_mul (show 12*(c.length+1)≤48 by omega) (show c.length+1≤4 by omega)
    have b := Nat.mul_le_mul_left (4*(n+1)) (show c.length+1≤4 by omega)
    cases e : automatic n c <;> simp only [normalizeRows,e,if_true,if_false,Bool.false_eq_true,
      List.filter_cons,Bool.not_false,Bool.not_true,h.1,List.map_cons,true_and,List.length_cons,Nat.succ_mul cs.length] <;> omega

def parseT (q : SparseQ) (ne : q.flags≠[]) (short : ∀ c∈q.clauses,c.length≤3) : Work Compiler.Input :=
  let r := normalizeRows q.flags.length q.clauses
  have eq : r.value=(normalize q ne short).cs := (normalize_rows_time _ _ short).1
  let f : Compiler.Input := ⟨q.flags.map (!·),r.value, (normalize q ne short).nonempty,
    eq.symm ▸ (normalize q ne short).shape,eq.symm ▸ (normalize q ne short).short⟩
  ⟨f,r.ticks+8*q.flags.length+4⟩

theorem parse_correct (q : SparseQ) (ne short) : (parseT q ne short).value=normalize q ne short := by
  have ext {a b : Compiler.Input} (ef : a.flags=b.flags) (ec : a.cs=b.cs) : a=b := by
    cases a; cases b; cases ef; cases ec; rfl
  exact ext rfl (normalize_rows_time q.flags.length q.clauses short).1

def sparseProgram (q : SparseQ) (ne : q.flags≠[]) (short : ∀ c∈q.clauses,c.length≤3) : Work Drawing :=
  let p := parseT q ne short
  let g := program p.value
  ⟨g.value,p.ticks+g.ticks⟩

def sparsePoly : BoundPoly :=
  let s := BoundPoly.input
  1+s*(200+16*(s+1))+timePoly+8*s+4

theorem poly_mono (p : BoundPoly) {m n : Nat} (le : m≤n) : p.eval m≤p.eval n := by
  induction p with
  | constant => exact Nat.le_refl _
  | input => exact le
  | plus _ _ a b => exact Nat.add_le_add a b
  | times _ _ a b => exact Nat.mul_le_mul a b

theorem sparse_reduction (q : SparseQ) (ne : q.flags≠[]) (short : ∀ c∈q.clauses,c.length≤3) :
    (NormalGarden.Win (sparseProgram q ne short).value.position ↔ q.True) ∧
    NormalGarden.Win (GardenQBF.flip (sparseProgram q ne short).value.position) ∧
    (sparseProgram q ne short).ticks≤sparsePoly.eval (sparseBits q) := by
  let f := normalize q ne short
  have spec := normalize_rows_time q.flags.length q.clauses short
  have paper := unary_outcome_reduction f
  have mul : (liveRows q).length≤q.clauses.length := List.length_filter_le _ _
  have len : scale f≤sparseBits q := by simp [f,scale,n,normalize,sparseBits]; omega
  have ncap : q.flags.length≤sparseBits q := by unfold sparseBits; omega
  have ccap : q.clauses.length≤sparseBits q := by unfold sparseBits; omega
  have ct := Nat.mul_le_mul ccap (show 200+16*(q.flags.length+1)≤200+16*(sparseBits q+1) by omega)
  have runCap := Nat.le_trans paper.2.2.1 (poly_mono timePoly len)
  dsimp only [sparseProgram]
  rw [parse_correct]
  refine ⟨paper.1.trans (source_correct ..),paper.2.1,?_⟩
  change (normalizeRows q.flags.length q.clauses).ticks+8*q.flags.length+4+(program f).ticks≤
    1+sparseBits q*(200+16*(sparseBits q+1))+timePoly.eval (sparseBits q)+8*sparseBits q+4
  omega

end UnaryGarden.Source
