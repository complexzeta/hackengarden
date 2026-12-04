import UnaryRuns

namespace UnaryGarden.Compiler

def vars (i : Nat) (bs : List Bool) := bs.map (Card.var i)

theorem split_admin {f : Input} {k t : Nat} {xs : List Card} (o : Ordered f k xs t)
    (lt : k<t) (adm : k%3≠1) : ∃ bs rest, xs=vars (k/3) bs++(.gate k::rest) ∧ Ordered f (k+1) rest t := by
  induction o with
  | nil => omega
  | gate h => exact ⟨[],_,rfl,h⟩
  | @var k i b xs t eq _ _ ih =>
    obtain ⟨bs,rest,he,h⟩ := ih lt adm
    exact ⟨b::bs,rest,by simp [vars,he,eq],h⟩
  | clause h => contradiction

theorem split_read {f : Input} {k t : Nat} {xs : List Card} (o : Ordered f k xs t)
    (lt : k<t) (read : k%3=1) : ∃ js rest, xs=cls js++(.gate k::rest) ∧ Ordered f (k+1) rest t := by
  induction o with
  | nil => omega
  | gate h => exact ⟨[],_,rfl,h⟩
  | var => contradiction
  | @clause k j xs t _ _ ih =>
    obtain ⟨js,rest,he,h⟩ := ih lt read
    exact ⟨j::js,rest,by simp [cls,he],h⟩

def segment (i : Nat) (pre : List Bool) (js : List Nat) (post : List Bool) :=
  vars i pre ++ (.gate (3*i)::cls js ++ (.gate (3*i+1)::vars i post))

theorem split_segment {f : Input} {i : Nat} {xs : List Card} (o : Ordered f (3*i) xs (count f))
    (hi : i<n f) : ∃ pre js post rest, xs=segment i pre js post++(.gate (3*i+2)::rest) ∧
      Ordered f (3*(i+1)) rest (count f) := by
  have lt : 3*i+2<count f := by unfold count; omega
  obtain ⟨pre,l₁,e₁,h₁⟩ := split_admin o (by omega) (by omega)
  obtain ⟨js,l₂,e₂,h₂⟩ := split_read h₁ (by omega) (by omega)
  obtain ⟨post,rest,e₃,h₃⟩ := split_admin h₂ (by omega) (by omega)
  refine ⟨pre,js,post,rest,?_,?_⟩
  · simp [e₁,e₂,e₃,segment,List.append_assoc,show (3*i+1+1)/3=i by omega]
  · exact (show 3*i+1+1+1=3*(i+1) by omega) ▸ h₃

def bitAt (j : Nat) : Card → Option Bool
  | .var i b => if i=j then some b else none
  | _ => none

def stock (f : Input) (i : Nat) := if allQ f i then [false,true] else [false]

theorem filter_vars (i j : Nat) (bs : List Bool) : (vars i bs).filterMap (bitAt j)=if i=j then bs else [] := by
  induction bs with
  | nil => simp [vars]
  | cons b bs ih => by_cases h : i=j <;> simp_all [vars,bitAt]

theorem filter_cls (i : Nat) (js : List Nat) : (cls js).filterMap (bitAt i)=[] := by
  induction js <;> simp_all [cls,bitAt]

theorem stock_deck (f : Input) (i k j : Nat) :
    (deck f i k).filterMap (bitAt j)=if i≤j ∧ j<i+k then stock f j else [] := by
  induction k generalizing i with
  | zero => simp [deck]; omega
  | succ k ih =>
    have v : variables f i=vars i (stock f i) := by cases h : allQ f i <;> simp [variables,stock,vars,h]
    simp only [deck,List.filterMap_append,List.filterMap_cons,bitAt,List.filterMap_nil,List.nil_append,v,filter_vars,ih]
    by_cases eq : i=j
    · subst j; simp [show ¬i+1≤i by omega]
    · by_cases between : i+1≤j ∧ j<i+1+k
      · simp [eq,between,show i≤j ∧ j<i+(k+1) by omega]
      · simp [eq,between,show ¬(i≤j ∧ j<i+(k+1)) by omega]

theorem stock_root (f : Input) {xs : List Card} (p : xs.Perm (cards f)) (j : Nat) (hj : j<n f) :
    (xs.filterMap (bitAt j)).Perm (stock f j) := by
  have pr := p.filterMap (bitAt j)
  change (xs.filterMap _).Perm (((deck f 0 (n f))++cls (List.range f.cs.length)).filterMap _) at pr
  simpa [List.filterMap_append,stock_deck,filter_cls,hj] using pr

theorem old_absent {f : Input} {xs : List Card} {k t : Nat} (o : Ordered f k xs t) (i : Nat) (old : 3*i+2<k) :
    xs.filterMap (bitAt i)=[] := by
  induction o with
  | nil => rfl
  | gate _ ih => exact ih (by omega)
  | @var k j b xs t eq _ _ ih => simp only [List.filterMap_cons,bitAt,if_neg (show j≠i by omega)]; exact ih old
  | clause _ _ ih => exact ih old

def inventory (f : Input) (i : Nat) (xs : List Card) :=
  ∀ j,i≤j → j<n f → (xs.filterMap (bitAt j)).Perm (stock f j)

theorem segment_inventory {f : Input} {i : Nat} {pre js post rest} (hi : i<n f)
    (inv : inventory f i (segment i pre js post++(.gate (3*i+2)::rest)))
    (o : Ordered f (3*(i+1)) rest (count f)) :
    (pre++post).Perm (stock f i) ∧ inventory f (i+1) rest := by
  constructor
  · have h := inv i (Nat.le_refl _) hi
    simpa [segment,List.filterMap_append,filter_cls,filter_vars,bitAt,old_absent o i (by omega)] using h
  · intro j ge lt; have h := inv j (by omega) lt
    simpa [segment,List.filterMap_append,filter_cls,filter_vars,bitAt,show i≠j by omega] using h

theorem Ordered.increasing {f : Input} {k t : Nat} (o : Ordered f k xs t) : k≤t := by
  induction o <;> omega

theorem empty_after {f : Input} {xs : List Card} (o : Ordered f (count f) xs (count f))
    (v : ∀ a∈xs,Valid f a) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons a as =>
    cases o with
    | gate h => have := h.increasing; omega
    | var eq _ _ => have hi := (v _ (.head _)).1; unfold count at eq; omega
    | clause eq => unfold count at eq; omega

end UnaryGarden.Compiler
