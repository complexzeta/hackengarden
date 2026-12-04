import UnaryData

namespace UnaryGarden.Compiler
open XorBounds Words GardenFormula SuitedGame

def cls (js : List Nat) := js.map Card.clause
def residual (f : Input) (i : Nat) (b : Bool) (js : List Nat) :=
  js.filter (fun j => (cl f j)[i]? != some (some b))
def witnessed (f : Input) (i : Nat) (b : Bool) (js : List Nat) :=
  js.filter (fun j => (cl f j)[i]? == some (some b))
def T (f : Input) (fs : List Bool) (i : Nat) (js : List Nat) :=
  Protocol.truth fs i (fun row => ∀ j∈js,Protocol.hit i row (cl f j))

theorem truth_congr {P Q : Cover.Row→Prop} (h : ∀ r,P r↔Q r) (fs : List Bool) (i : Nat) :
    Protocol.truth fs i P ↔ Protocol.truth fs i Q := by
  have eq : P=Q := funext fun r => propext (h r)
  rw [eq]

theorem t_step (f : Input) (fs : List Bool) (i : Nat) (js : List Nat) (all : Bool) :
    T f (all::fs) i js ↔ Protocol.quantify all (fun b => T f fs (i+1) (residual f i b js)) := by
  have branch (b : Bool) : Protocol.truth fs (i+1) (fun tail => ∀ j∈js,Protocol.hit i (b::tail) (cl f j)) ↔
      T f fs (i+1) (residual f i b js) := by
    apply truth_congr; intro r
    constructor
    · intro ok j h; obtain ⟨mem,ne⟩ := List.mem_filter.1 h
      exact (ok j mem).resolve_left (by simpa [InClause] using ne)
    · intro ok j h; by_cases hit : InClause (cl f j) (i,b)
      · exact Or.inl hit
      · exact Or.inr (ok j (List.mem_filter.2 ⟨h,by simpa [InClause] using hit⟩))
  cases all
  · exact exists_congr branch
  · exact forall_congr' branch

theorem t_root (f : Input) : T f f.flags 0 (List.range f.cs.length) ↔ Protocol.trueMatrix f.flags 0 f.cs := by
  apply truth_congr; intro r
  constructor
  · intro h c hc
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hc
    simpa [cl,List.getElem?_eq_getElem hj,eq] using h j (List.mem_range.2 hj)
  · intro h j hj
    have lt := List.mem_range.1 hj
    apply h; simp [cl,List.getElem?_eq_getElem lt]

theorem fixed_card {f : Input} {a b : Card} {as' bs : List Card} {x : Nat}
    (only : ∀ t∈b::bs,group a=group t → t=b) (hw : RW f as' bs (update f a b x)) :
    RW f (a::as') (b::bs) x := by
  apply Wins.move (Pick.head _)
  intro t ts p eq
  have pm := pick_perm p
  obtain rfl := only t (pm.mem_iff.2 (.head _)) eq
  exact wins_perm hw (.refl _) pm.cons_inv

theorem single_gate {f : Input} {k : Nat} {x y : Nat} {ls rs : List Card}
    (eq : update f (.gate k) (.gate k) x=y) (next : RW f ls rs y) :
    RW f (.gate k::ls) (.gate k::rs) x := by
  apply fixed_card _ (eq ▸ next)
  intro a _ hg; cases a <;> simp_all [group] <;> omega

theorem single_clause {f : Input} {j : Nat} {x y : Nat} {ls rs : List Card}
    (eq : update f (.clause j) (.clause j) x=y) (next : RW f ls rs y) :
    RW f (.clause j::ls) (.clause j::rs) x := by
  apply fixed_card _ (eq ▸ next)
  intro a _ hg; cases a <;> simp_all [group] <;> omega

def Fresh (i : Nat) (cs : List Card) := ∀ t∈cs, group t≠3*i+1

theorem single_var {f : Input} {i : Nat} {a b : Bool} {x y : Nat} {ls rs : List Card}
    (fresh : Fresh i rs) (eq : update f (.var i a) (.var i b) x=y) (next : RW f ls rs y) :
    RW f (.var i a::ls) (.var i b::rs) x := by
  apply fixed_card _ (eq ▸ next)
  intro t ht hg; rcases List.mem_cons.1 ht with rfl|mem
  · rfl
  · exact False.elim (fresh t mem hg.symm)

theorem two_replies {f : Input} {i : Nat} {x : Nat} {ls rs : List Card} (fresh : Fresh i rs)
    (rest : ∀ b : Bool, RW f ls (.var i (!b)::rs) (update f (.var i false) (.var i b) x)) :
    RW f (.var i false::ls) (.var i false::.var i true::rs) x := by
  apply Wins.move (.head _)
  intro a bs p matchSuit
  have perm := pick_perm p
  have mem := perm.mem_iff.2 (.head _)
  rcases List.mem_cons.1 mem with rfl|mem
  · exact wins_perm (rest false) (.refl _) perm.cons_inv
  · rcases List.mem_cons.1 mem with rfl|hm
    · exact wins_perm (rest true) (.refl _) ((List.Perm.swap _ _ _).trans perm).cons_inv
    · exact False.elim (fresh _ hm matchSuit.symm)

theorem fresh_tail (f : Input) (i k : Nat) (js : List Nat) : Fresh i (deck f (i+1) k ++ cls js) := by
  intro a ha; rcases List.mem_append.1 ha with base|clause
  · have hh := (deck_mem _ _ _ _).1 base
    cases a <;> simp [group,InDeck] at * <;> omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.1 clause; simp [group]; omega

theorem fresh_gate {i k xs} (h : Fresh i xs) : Fresh i (.gate k::xs) := by
  intro a ha; rcases List.mem_cons.1 ha with rfl|h'
  · simp [group]; omega
  · exact h a h'

theorem collect {f : Input} {i : Nat} (hi : i<n f) (b : Bool) (js : List Nat)
    (good : ∀ j∈js,j<f.cs.length) (lp rp : List Card)
    (won : RW f (lp++cls (residual f i b js)) (rp++cls (residual f i b js))
      (score f (3*i+1) (sign f i b) 2)) :
    RW f (lp++cls js) (rp++cls js) (score f (3*i+1) (sign f i b) 2) := by
  let take := witnessed f i b js
  let leave := residual f i b js
  have rearrange (pad : List Card) : (cls take ++ (pad++cls leave)).Perm (pad++cls js) := by
    have h : (take++leave).Perm js := List.filter_append_perm _ _
    have hh := h.map Card.clause
    rw [List.map_append] at hh
    exact List.perm_append_comm_assoc _ _ _ |>.trans (hh.append_left pad)
  have aux (ls : List Nat) (hs : ∀ j∈ls, j<f.cs.length ∧ InClause (cl f j) (i,b)) :
      RW f (cls ls++(lp++cls leave)) (cls ls++(rp++cls leave)) (score f (3*i+1) (sign f i b) 2) := by
    induction ls with
    | nil => exact won
    | cons j ls ih =>
      have hj := hs j (.head _)
      exact single_clause ((read_sign f hi hj.1 b).2 hj.2) (ih (fun t ht => hs t (.tail _ ht)))
  apply wins_perm (aux take _) (rearrange lp) (rearrange rp)
  intro j hj; have mem := List.mem_filter.1 hj
  exact ⟨good j mem.1,by simpa [InClause] using mem.2⟩

/-- Counts provide a uniform way to permute a fixed number of administrative
cards past one another. Common lists of future cards and clauses are preserved. -/
macro "card_perm" : tactic => `(tactic|
  (apply List.perm_iff_count.2; intro z
   simp only [List.count_cons,List.count_nil,List.count_append,List.nil_append,List.cons_append]
   omega))

end UnaryGarden.Compiler
