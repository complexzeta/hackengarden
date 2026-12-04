import UnaryWords

/-! The ordered clause-witness game: at each variable the players determine its
sign and Left may discharge any clauses containing that sign. Invalid universal
read configurations allow no discharge. -/
namespace UnaryGarden.Protocol
open Cover Words

abbrev Matrix := List Request

/-- true indicates a universally quantified variable. -/
def quantify (all : Bool) (p : Bool→Prop) : Prop := if all then ∀ b,p b else ∃ b,p b

def truth : List Bool → Nat → (Row→Prop) → Prop
  | [], _, p => p []
  | all::fs, i, p => quantify all (fun b => truth fs (i+1) (fun tail => p (b::tail)))

/-- A clause has a true literal in this suffix of the assignment. -/
def hit : Nat → Row → Request → Prop
  | _, [], _ => False
  | i, b::bs, c => InClause c (i,b) ∨ hit (i+1) bs c

def trueMatrix (fs : List Bool) (i : Nat) (cs : Matrix) :=
  truth fs i (fun row => ∀ c∈cs,hit i row c)

/-- At a visible sign, every unspent false clause must carry over. An invisible
read can spend no clause. Left may defer a clause even when it could be spent. -/
def legal (i : Nat) (visible : Option Bool) (cs tail : Matrix) :=
  (∀ c∈tail,c∈cs) ∧ ∀ c∈cs, (¬∃ b, visible=some b ∧ InClause c (i,b)) → c∈tail

def witnesses : List Bool → Nat → Matrix → Prop
  | [], _, cs => cs=[]
  | false::fs, i, cs =>
      ∃ b tail, legal i (some b) cs tail ∧ witnesses fs (i+1) tail
  | true::fs, i, cs =>
      (∀ b, ∃ tail, legal i (some b) cs tail ∧ witnesses fs (i+1) tail) ∨
      (∃ tail, legal i none cs tail ∧ witnesses fs (i+1) tail)

private theorem truth_mono {p q : Row→Prop} (h : ∀ r,p r→q r) (fs : List Bool) (i : Nat) :
    truth fs i p → truth fs i q := by
  induction fs generalizing i p q with
  | nil => exact h []
  | cons a fs ih =>
    cases a with
    | false => rintro ⟨b,hb⟩; exact ⟨b,ih (fun r => h (b::r)) _ hb⟩
    | true => intro hw b; exact ih (fun r => h (b::r)) _ (hw b)

private def rest (i : Nat) (b : Bool) (cs : Matrix) := cs.filter (fun c => c[i]? != some (some b))

private theorem mem_rest (i : Nat) (b : Bool) (c : Request) (cs : Matrix) :
    c∈rest i b cs ↔ c∈cs ∧ ¬InClause c (i,b) := by simp [rest,InClause]

private theorem rest_legal (i : Nat) (b : Bool) (cs : Matrix) : legal i (some b) cs (rest i b cs) := by
  constructor
  · intro c h; exact ((mem_rest _ _ _ _).1 h).1
  · intro c h miss; exact (mem_rest _ _ _ _).2 ⟨h,fun e => miss ⟨b,rfl,e⟩⟩

private theorem rest_forced {i b cs tail} (ok : legal i (some b) cs tail) :
    ∀ c∈rest i b cs,c∈tail := by
  intro c hc; obtain ⟨h,neg⟩ := (mem_rest _ _ _ _).1 hc
  apply ok.2 c h; rintro ⟨x,eq,t⟩; cases eq; exact neg t

private theorem drop_rest (fs : List Bool) (i : Nat) (cs : Matrix) (b : Bool) :
    truth fs (i+1) (fun row => ∀ c∈cs,hit i (b::row) c) ↔ trueMatrix fs (i+1) (rest i b cs) := by
  constructor
  · apply truth_mono
    intro r h c hc; obtain ⟨old,neg⟩ := (mem_rest _ _ _ _).1 hc
    exact (h c old).resolve_left neg
  · apply truth_mono
    intro r h c hc
    by_cases now : InClause c (i,b)
    · exact Or.inl now
    · exact Or.inr (h c ((mem_rest _ _ _ _).2 ⟨hc,now⟩))

/-- Strategy equivalence, including cases in which Left defers a true clause,
spends no universal card before read, or uses the marker before read. -/
theorem ordered_equivalence (fs : List Bool) (i : Nat) (cs : Matrix) :
    witnesses fs i cs ↔ trueMatrix fs i cs := by
  induction fs generalizing i cs with
  | nil =>
    cases cs with
    | nil => simp [witnesses,trueMatrix,truth]
    | cons c cs =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (h c (.head _))
  | cons all fs ih =>
    have branch (b : Bool) :
        (∃ tail, legal i (some b) cs tail ∧ witnesses fs (i+1) tail) ↔
        truth fs (i+1) (fun row => ∀ c∈cs,hit i (b::row) c) := by
      rw [drop_rest]
      constructor
      · rintro ⟨tail,ok,won⟩
        exact truth_mono (fun r h c hc => h c (rest_forced ok c hc)) fs (i+1) ((ih _ _).1 won)
      · intro h; exact ⟨_,rest_legal _ _ _,(ih _ _).2 h⟩
    cases all with
    | false =>
      constructor
      · rintro ⟨b,tail,ok,won⟩; exact ⟨b,(branch b).1 ⟨tail,ok,won⟩⟩
      · rintro ⟨b,hb⟩; exact ⟨b,(branch b).2 hb⟩
    | true =>
      constructor
      · rintro (h|⟨tail,weak,won⟩) b
        · exact (branch b).1 (h b)
        · apply (branch b).1
          exact ⟨tail,⟨weak.1,fun c hc _ => weak.2 c hc (by simp)⟩,won⟩
      · intro h; exact Or.inl (fun b => (branch b).2 (h b))

end UnaryGarden.Protocol
