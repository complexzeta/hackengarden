import QsatBridge
import BinaryHeights

namespace Hackengarden.QsatBridge
open FirstOrder DescriptiveComplexity FirstOrder.Language FirstOrder.Language.Structure
open GardenFormula NormalGarden

/-- Binary relation tables on a numbered finite universe. -/
structure Table (n : Nat) where
  var : Fin n → Bool
  allQ : Fin n → Bool
  prec : Fin n → Fin n → Bool
  cl : Fin n → Bool
  pos : Fin n → Fin n → Bool
  neg : Fin n → Fin n → Bool

def Table.model (T : Table n) : Language.qsat.Structure (Fin n) where
  RelMap := fun {k} r => match r with
    | .isVar => fun v => T.var (v 0)
    | .allVar => fun v => T.allQ (v 0)
    | .prefixLt => fun v => T.prec (v 0) (v 1)
    | .isClause => fun v => T.cl (v 0)
    | .posIn => fun v => T.pos (v 0) (v 1)
    | .negIn => fun v => T.neg (v 0) (v 1)

def Table.valid (T : Table n) := decide (
    (∀ x y, T.prec x y=true → T.var x=true ∧ T.var y=true) ∧
    (∀ x, T.prec x x=false) ∧
    (∀ x y z, T.prec x y=true → T.prec y z=true → T.prec x z=true) ∧
    (∀ x y, T.var x=true → T.var y=true → x≠y → T.prec x y=true ∨ T.prec y x=true))

theorem valid_spec (T : Table n) : letI := T.model; T.valid=true ↔ QsatWf (Fin n) := by
  letI := T.model
  unfold Table.valid
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun x => by change ¬T.prec x x=true; simp [b],c,d⟩
  · intro w
    exact ⟨w.isVar_of_prec,fun x => Bool.eq_false_iff.2 (w.irrefl x),w.trans,w.total⟩

def Table.live (T : Table n) (c : Fin n) := T.cl c && !((List.finRange n).any fun v => T.var v && T.pos c v && T.neg c v)

def Table.before (T : Table n) (a b : Fin n) :=
  if T.var a then !T.var b || decide (a=b) || T.prec b a else !T.var b

def Table.vars (T : Table n) := ((List.finRange n).filter T.var).mergeSort T.before
def Table.clauses (T : Table n) := (List.finRange n).filter T.live

theorem live_spec (T : Table n) (c : Fin n) : letI := T.model; T.live c=true ↔ Live c := by
  letI := T.model
  change _ ↔ T.cl c=true ∧ ¬∃ v, T.var v=true ∧ T.pos c v=true ∧ T.neg c v=true
  simp only [Table.live,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,List.any_eq_true]
  simp [and_assoc]

private theorem listed (T : Table n) :
    (∀ x, x∈T.vars ↔ T.var x=true) ∧ T.vars.Nodup ∧
    (∀ x, x∈T.clauses ↔ T.live x=true) ∧ T.clauses.Nodup := by
  have pm := List.mergeSort_perm ((List.finRange n).filter T.var) T.before
  exact ⟨fun x => pm.mem_iff.trans (by simp),pm.nodup_iff.2 ((List.nodup_finRange n).filter _),
    fun x => by simp [Table.clauses],(List.nodup_finRange n).filter _⟩

private def enumerate {α : Type} [DecidableEq α] {p : α→Prop} (ls : List α)
    (mem : ∀ x,x∈ls ↔ p x) (nd : ls.Nodup) : Fin ls.length ≃ {x // p x} :=
  {toFun := fun i => ⟨ls.get i,(mem _).1 (List.get_mem ..)⟩
   invFun := fun x => ⟨ls.idxOf x.val,List.idxOf_lt_length_iff.2 ((mem _).2 x.property)⟩
   left_inv := fun i => Fin.ext (nd.idxOf_getElem i.val i.isLt)
   right_inv := fun x => Subtype.ext (List.getElem_idxOf _)}

private theorem before_sorted (T : Table n) (hv : T.valid=true) :
    T.vars.Pairwise (fun a b => T.before a b=true) := by
  simp only [Table.valid,decide_eq_true_eq] at hv
  obtain ⟨_,irr,tr,total⟩ := hv
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    cases va : T.var a <;> cases vb : T.var b <;> cases vc : T.var c <;>
      simp_all [Table.before] <;> grind
  · intro a b
    cases va : T.var a <;> cases vb : T.var b <;> simp_all [Table.before] <;> grind

private def tableLayout (T : Table n) (hv : T.valid=true) : letI := T.model; Layout (Fin n) := by
  letI := T.model
  have l := listed T
  let vs := enumerate (p:=IsQVar) T.vars l.1 l.2.1
  let cs := enumerate (p:=Live) T.clauses (fun x => (l.2.2.1 x).trans (live_spec T x)) l.2.2.2
  refine ⟨_,_,vs,cs,?_⟩
  intro i j
  have irr := ((valid_spec T).1 hv).irrefl
  have tr := ((valid_spec T).1 hv).trans
  have step (a b : Fin T.vars.length) (h : a<b) : QPrec (vs b).val (vs a).val := by
    have sorted := (List.pairwise_iff_get.1 (before_sorted T hv)) a b h
    have va := (l.1 _).1 (T.vars.get_mem a)
    have vb := (l.1 _).1 (T.vars.get_mem b)
    have ne : T.vars.get a ≠ T.vars.get b := fun e => (ne_of_lt h) (l.2.1.get_inj_iff.1 e)
    change T.prec (T.vars.get b) (T.vars.get a)=true
    simp only [Table.before,va,vb,if_true,decide_eq_false ne,Bool.not_true,Bool.false_or] at sorted
    exact sorted
  constructor
  · intro h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (irr _ (tr _ _ _ h (step i j lt)))
    · subst j; exact False.elim (irr _ h)
    · exact gt
  · exact fun h => step _ _ h

def Table.matrix (T : Table n) : QCNF :=
  let vs := T.vars
  ⟨vs.map T.allQ, T.clauses.map (fun c => vs.map fun v =>
    if T.pos c v then some true else if T.neg c v then some false else none)⟩

/-- A malformed prefix produces the empty garden. Every other branch of this
    procedure uses finite scans, comparison sorting, and the unit-garden encoder. -/
def Table.output (T : Table n) : Position :=
  if T.valid then encode T.matrix else ⟨[],[],[]⟩

private theorem matrix_instance (T : Table n) (hv : T.valid=true) :
    letI := T.model
    T.matrix.toInstance = toInput (tableLayout T hv) := by
  classical
  letI := T.model
  have van (i : Fin T.vars.length) : ((tableLayout T hv).vs i).val=T.vars[i.val] := rfl
  have can (i : Fin T.clauses.length) : ((tableLayout T hv).cs i).val=T.clauses[i.val] := rfl
  have q (i : Nat) : T.matrix.toInstance.univ i = (toInput (tableLayout T hv)).univ i := by
    by_cases hi : i<T.vars.length
    · change ((T.vars.map T.allQ)[i]?).getD false = _
      simp only [toInput,show (tableLayout T hv).n=T.vars.length from rfl,hi,↓reduceDIte,van]
      rw [List.getElem?_map,List.getElem?_eq_getElem hi]
      apply Bool.eq_iff_iff.2
      rw [decide_eq_true_eq]
      rfl
    · simp [Table.matrix,QCNF.toInstance,toInput,show (tableLayout T hv).n=T.vars.length from rfl,hi,
          List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  have l (c i : Nat) : T.matrix.toInstance.literal c i = (toInput (tableLayout T hv)).literal c i := by
    by_cases hc : c<T.clauses.length
    · by_cases hi : i<T.vars.length
      · simp only [Table.matrix,QCNF.toInstance,toInput,show (tableLayout T hv).n=T.vars.length from rfl,
          show (tableLayout T hv).c=T.clauses.length from rfl,hi,hc,↓reduceDIte,can,van,
          List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hc,Option.map_some,Option.getD_some]
        have posI : Pos ((tableLayout T hv).cs ⟨c,hc⟩).val ((tableLayout T hv).vs ⟨i,hi⟩).val ↔ T.pos T.clauses[c] T.vars[i]=true := Iff.rfl
        have negI : Neg ((tableLayout T hv).cs ⟨c,hc⟩).val ((tableLayout T hv).vs ⟨i,hi⟩).val ↔ T.neg T.clauses[c] T.vars[i]=true := Iff.rfl
        simp only [posI,negI]
      · simp [Table.matrix,QCNF.toInstance,toInput,show (tableLayout T hv).n=T.vars.length from rfl,
          show (tableLayout T hv).c=T.clauses.length from rfl,hi,hc,List.getElem?_eq_getElem hc,
          List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    · simp [Table.matrix,QCNF.toInstance,toInput,show (tableLayout T hv).c=T.clauses.length from rfl,hc,
          List.getElem?_eq_none (Nat.le_of_not_gt hc)]
  have nEq : T.matrix.toInstance.n=(tableLayout T hv).n := by
    change (T.vars.map _).length=T.vars.length; simp
  have cEq : T.matrix.toInstance.c=(tableLayout T hv).c := by
    change (T.clauses.map _).length=T.clauses.length; simp
  cases e : T.matrix.toInstance with
  | mk a b c d =>
    cases e' : toInput (tableLayout T hv) with
    | mk a' b' c' d' =>
      congr 1
      · change T.matrix.toInstance.n=(toInput (tableLayout T hv)).n at nEq
        simpa only [e,e'] using nEq
      · change T.matrix.toInstance.c=(toInput (tableLayout T hv)).c at cEq
        simpa only [e,e'] using cEq
      · funext j; simpa only [e,e'] using q j
      · funext j k; simpa only [e,e'] using l j k

theorem table_correct (T : Table n) :
    letI := T.model
    QSAT.Holds (Fin n) ↔ Win T.output := by
  letI := T.model
  change QsatWf _ ∧ QsatWins _ _ ↔ _
  cases hv : T.valid with
  | false =>
    have wf : ¬QsatWf (Fin n) := fun w => by have := (valid_spec T).2 w; simp_all
    simp [Table.output,hv,wf,bare_wins,nim]
  | true =>
    have wf := (valid_spec T).1 hv
    simp only [Table.output,hv,if_true,wf,true_and]
    rw [←encode_correct,TrueQBF,matrix_instance T hv]
    let P := tableLayout T hv
    exact eval_bridge P wf P.n (Nat.le_refl _) _ _ _ (by intro i; simp [i.isLt]) (by simp)

#print axioms table_correct

/-- Bit tableaux can be supplied as literal lists. Out-of-range entries are zero. -/
structure Dense (n : Nat) where
  var : List Bool
  allQ : List Bool
  prec : List (List Bool)
  cl : List Bool
  pos : List (List Bool)
  neg : List (List Bool)

def Dense.table (E : Dense n) : Table n :=
  let one (ls : List Bool) (x : Fin n) := ls[x.val]?.getD false
  let two (ls : List (List Bool)) (x y : Fin n) := one (ls[x.val]?.getD []) y
  ⟨one E.var,one E.allQ,two E.prec,one E.cl,two E.pos,two E.neg⟩

def Table.words (T : Table n) (side : Bool) : List (List Bool) :=
  if T.valid then
    let f := T.matrix
    (runBits f (buildSlots f.quantifiers.length f.rows.length side)).value
  else []

def wordsGarden (redWords blueWords : List (List Bool)) : Position :=
  ⟨redWords.map (fun bs => readNat bs-1),blueWords.map (fun bs => readNat bs-1),[]⟩

theorem words_output (T : Table n) :
    wordsGarden (T.words true) (T.words false)=T.output := by
  cases v : T.valid with
  | false => simp [Table.words,Table.output,wordsGarden,v]
  | true =>
    have hand (side : Bool) :
        (T.words side).map (fun bs => readNat bs-1)=
        (if side then red T.matrix.toInstance else blue T.matrix.toInstance) := by
      have h := (sequential_encoder T.matrix side).1
      simp only [Table.words,v,if_true]
      have eq := congrArg (List.map (fun t : Nat => t-1)) h
      simpa only [List.map_map,Function.comp_def,Nat.add_one_sub_one,List.map_id_fun] using eq.trans (by simp [List.map_map,Function.comp_def])
    simp only [wordsGarden,hand,Bool.false_eq_true,if_false,if_true,Table.output,v]
    rfl

theorem dense_qsat_iff_flowers (E : Dense n) :
    letI := E.table.model
    QSAT.Holds (Fin n) ↔ Win (wordsGarden (E.table.words true) (E.table.words false)) := by
  rw [words_output]
  exact table_correct _

theorem table_dimensions (T : Table n) :
    T.matrix.quantifiers.length≤n ∧ T.matrix.rows.length≤n ∧ formulaSize T.matrix≤1+2*n+n*n := by
  have a : T.vars.length≤n := by
    have pm := List.mergeSort_perm ((List.finRange n).filter T.var) T.before
    simpa only [Table.vars,pm.length_eq,List.length_finRange] using
      (show ((List.finRange n).filter T.var).length≤n by simpa using List.length_filter_le T.var (List.finRange n))
  have b : T.clauses.length≤n := by simpa [Table.clauses] using List.length_filter_le T.live (List.finRange n)
  have rows : (T.matrix.rows.map List.length).sum=T.clauses.length*T.vars.length := by
    change (((T.clauses.map _).map List.length)).sum=_
    simp only [List.map_map,Function.comp_def,List.length_map]
    generalize T.clauses=xs
    induction xs with
    | nil => simp
    | cons c cs ih => simp [Nat.succ_mul,ih,Nat.add_comm]
  have hn : T.matrix.quantifiers.length=T.vars.length := by simp [Table.matrix]
  have hc : T.matrix.rows.length=T.clauses.length := by simp [Table.matrix]
  have p := Nat.mul_le_mul b a
  rw [formulaSize,hn,hc,rows]
  omega

#print axioms dense_qsat_iff_flowers
#print axioms table_dimensions

end Hackengarden.QsatBridge
