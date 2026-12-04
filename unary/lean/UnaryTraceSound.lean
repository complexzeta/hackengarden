import UnaryReadout

namespace UnaryGarden.Compiler
open XorBounds Words

def decVar (i : Nat) : List Card → Bool → Bool
  | [],d => d
  | .gate k::as,d => if k=3*i then true else decVar i as d
  | .var j _::as,d => if j=i then false else decVar i as d
  | .clause _::as,d => decVar i as d

theorem dec_append (i : Nat) (xs ys : List Card) (d : Bool) :
    decVar i (xs++ys) d=decVar i xs (decVar i ys d) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases a <;> simp [decVar,ih]

theorem dec_vars (i j : Nat) (bs : List Bool) (d : Bool) :
    decVar j (vars i bs) d = if bs.isEmpty then d else if i=j then false else d := by
  induction bs with
  | nil => rfl
  | cons b bs ih => by_cases e : i=j <;> simp_all [vars,decVar] <;> split <;> rfl

theorem dec_cls (j : Nat) (js : List Nat) (d : Bool) : decVar j (cls js) d=d := by
  induction js <;> simp_all [cls,decVar]

def assigned (f : Input) (u : Nat→Bool) (xs : List Card) (i : Nat) :=
  if allQ f i then u i else decVar i xs false

theorem assigned_now (f : Input) (u : Nat→Bool) (i : Nat) (pre js post rest) :
    assigned f u (segment i pre js post ++ (.gate (3*i+2)::rest)) i = value f u i pre := by
  simp [assigned,value,segment,dec_append,dec_vars,decVar]
  split <;> cases pre <;> simp_all

theorem assigned_later (f : Input) (u : Nat→Bool) {i j : Nat} (lt : i<j) (pre js post rest) :
    assigned f u (segment i pre js post ++ (.gate (3*i+2)::rest)) j = assigned f u rest j := by
  simp [assigned,segment,dec_append,dec_vars,dec_cls,decVar,show i≠j by omega,
    show 3*i≠3*j by omega,show 3*i+1≠3*j by omega,show 3*i+2≠3*j by omega]

/-- Hitting the upper endpoint certifies that the previous endpoint was attained
and that a stated predicate holds. -/
def Track (f : Input) (u : Nat→Bool) (xs : List Card) (a b : Nat) (p : Prop) :=
  ∀ x,x≤a → run f u x xs≤b ∧ (b≤run f u x xs → x=a ∧ p)

theorem run_mono (f : Input) (u : Nat→Bool) (xs : List Card) {x y : Nat} (h : x≤y) :
    run f u x xs≤run f u y xs := by
  induction xs generalizing x y with
  | nil => exact h
  | cons a as ih => exact ih (round_mono _ _ h)

theorem track_exact (f : Input) (u : Nat→Bool) (xs : List Card) {a b : Nat} (bp : 0<b)
    (ref : run f u a xs=b) (pred : run f u (a-1) xs=b-1) : Track f u xs a b True := by
  intro x hx
  have ub := run_mono f u xs hx
  rw [ref] at ub
  refine ⟨ub,fun hits => ⟨?_,trivial⟩⟩
  by_cases e : x=a
  · exact e
  · have hh := run_mono f u xs (show x≤a-1 by omega)
    rw [pred] at hh; omega

theorem track_score (f : Input) (u : Nat→Bool) (xs : List Card) {k l s t : Nat}
    (exactAt : ∀ r,r<4 → run f u (score f k s r) xs=score f l t r) :
    Track f u xs (score f k s 2) (score f l t 2) True := by
  apply track_exact f u xs (by have := score_pos f l t; omega) (exactAt 2 (by decide))
  have h (k s : Nat) : score f k s 2-1=score f k s 1 := by unfold score block; omega
  rw [h,h,exactAt 1 (by decide)]

theorem Track.join {f u xs ys a b c p q} (h : Track f u xs a b p) (g : Track f u ys b c q) :
    Track f u (xs++ys) a c (p ∧ q) := by
  intro x hx
  rw [run_append]
  obtain ⟨bound₁,eq₁⟩ := h x hx
  obtain ⟨bound₂,eq₂⟩ := g _ bound₁
  refine ⟨bound₂,fun hit => ?_⟩
  obtain ⟨eq,hq⟩ := eq₂ hit
  obtain ⟨rfl,hp⟩ := eq₁ (Nat.le_of_eq eq.symm)
  exact ⟨rfl,hp,hq⟩

theorem Track.implies {f u xs a b p q} (h : Track f u xs a b p) (imp : p→q) : Track f u xs a b q :=
  fun x hx => ⟨(h x hx).1,fun e => ⟨((h x hx).2 e).1,imp ((h x hx).2 e).2⟩⟩

theorem read_track (f : Input) (u : Nat→Bool) {i s b} (js : List Nat) (ok : ∀j∈js,j<f.cs.length)
    (read : properRead f i s b) :
    Track f u (cls js) (score f (3*i+1) s 2) (score f (3*i+1) s 2)
      (∀j∈js,InClause (cl f j) (i,b)) := by
  induction js with
  | nil => intro x hx; exact ⟨hx,fun hh => ⟨Nat.le_antisymm hx hh,by simp⟩⟩
  | cons j js ih =>
    have hj := ok j (.head _)
    have single : Track f u [.clause j] (score f (3*i+1) s 2) (score f (3*i+1) s 2) (InClause (cl f j) (i,b)) := by
      intro x hx
      have le : update f (.clause j) (.clause j) x≤x := matching_reply _ _ _ (Nat.le_of_lt (bound_strict f (a:=.clause j) hj rfl))
      change _ ∧ (_≤update f (.clause j) (.clause j) x → _)
      refine ⟨Nat.le_trans le hx,fun hh => ?_⟩
      obtain rfl : x=score f (3*i+1) s 2 := by omega
      exact ⟨rfl,read j hj (by omega)⟩
    exact (single.join (ih (fun z hz => ok z (.tail _ hz)))).implies (by intro ⟨head,tail⟩ z hz; rcases List.mem_cons.1 hz with rfl|h; exact head; exact tail _ h)

theorem track_segment (f : Input) (u : Nat→Bool) {i pre post} (js : List Nat) (hi : i<n f)
    (inv : (pre++post).Perm (stock f i)) (ok : ∀j∈js,j<f.cs.length) :
    Track f u (segment i pre js post) (score f (3*i) (startData f i) 2) (score f (3*i+2) (endData f i) 2)
      (∀j∈js,InClause (cl f j) (i,value f u i pre)) := by
  obtain ⟨s,hs,pr,exactAt⟩ := local_data f u hi inv
  have p₁ := track_score f u (vars i pre) (fun r hr => (exactAt r hr).1)
  have p₂ := track_score f u (vars i post) (fun r hr => (exactAt r hr).2)
  have gate₁ := track_score f u [.gate (3*i)] (fun r hr => within_gate f (k:=3*i) (r:=r) (by omega) hs hr)
  have gate₂ := track_score f u [.gate (3*i+1)] (fun r hr => within_gate f (k:=3*i+1) (r:=r) (by omega) hs hr)
  exact (p₁.join (gate₁.join ((read_track f u js ok pr).join (gate₂.join p₂)))).implies (fun h => h.2.2.1)


def evidence (f : Input) (u : Nat→Bool) (i : Nat) (xs : List Card) :=
  ∀ j,.clause j∈xs → ∃ k,i≤k ∧ k<n f ∧ InClause (cl f j) (k,assigned f u xs k)

theorem split_clause_mem (i j : Nat) (pre js post rest) :
    .clause j∈segment i pre js post++(.gate (3*i+2)::rest) ↔ j∈js ∨ .clause j∈rest := by
  simp [segment,vars,cls]

theorem join_evidence (f : Input) (u : Nat→Bool) (i : Nat) (pre js post rest) (hi : i<n f)
    (here : ∀ j∈js,InClause (cl f j) (i,value f u i pre)) (later : evidence f u (i+1) rest) :
    evidence f u i (segment i pre js post++(.gate (3*i+2)::rest)) := by
  intro j mem
  rcases (split_clause_mem _ _ _ _ _ _).1 mem with now|tail
  · exact ⟨i,Nat.le_refl _,hi,by rw [assigned_now]; exact here _ now⟩
  · obtain ⟨k,ge,lt,h⟩ := later _ tail
    exact ⟨k,by omega,lt,by rw [assigned_later f u (by omega)]; exact h⟩

theorem suffix_sound (f : Input) (u : Nat→Bool) (len i : Nat) (stop : i+len=n f) (hi : i<n f)
    (xs : List Card) (v : ∀ a∈xs,Valid f a) (inv : inventory f i xs) (o : Ordered f (3*i) xs (count f))
    (x : Nat) (upper : x≤score f (3*i) (startData f i) 2) (win : 0<run f u x xs) :
    x=score f (3*i) (startData f i) 2 ∧ evidence f u i xs := by
  induction len generalizing i xs x with
  | zero => omega
  | succ len ih =>
    obtain ⟨pre,js,post,rest,rfl,ord⟩ := split_segment o hi
    obtain ⟨stockNow,stockNext⟩ := segment_inventory hi inv ord
    have hj (j) (h : j∈js) : j<f.cs.length := v _ ((split_clause_mem _ _ _ _ _ _).2 (.inl h))
    have vr (a) (h : a∈rest) := v a (List.mem_append_right _ (.tail _ h))
    have seg := track_segment f u js hi stockNow hj
    let y := run f u x (segment i pre js post)
    let z := update f (.gate (3*i+2)) (.gate (3*i+2)) y
    change 0<run f u x (_++_) at win
    rw [run_append] at win
    change 0<run f u z rest at win
    obtain ⟨bound,attain⟩ := seg x upper
    change y≤_ at bound
    by_cases last : i+1=n f
    · have atEnd : 3*(i+1)=count f := by rw [last,count]
      have empty := empty_after (atEnd ▸ ord) vr
      subst rest
      change 0<z at win
      have fit := score_fit f (3*i+2) (end_fit f i) (by decide : 2<4)
      have needed := (final_gate f i last y (by omega)).1 win
      change score f (count f-1) (endData f (n f-1)) 2≤y at needed
      rw [show count f-1=3*i+2 by unfold count; omega, show n f-1=i by omega] at needed
      obtain ⟨eq,now⟩ := attain needed
      exact ⟨eq,join_evidence f u i pre js post [] hi now (by intro j h; cases h)⟩
    · have nx : i+1<n f := by omega
      have gate := track_score f u [.gate (3*i+2)] (fun r hr => connect_gate f i r nx hr)
      obtain ⟨bound₂,attain₂⟩ := gate y bound
      obtain ⟨eq,next⟩ := ih (i+1) (by omega) nx rest vr stockNext ord z bound₂ win
      have eqy := (attain₂ (Nat.le_of_eq eq.symm)).1
      obtain ⟨eqx,now⟩ := attain (Nat.le_of_eq eqy.symm)
      exact ⟨eqx,join_evidence f u i pre js post rest hi now next⟩

theorem successful_evidence (f : Input) (u : Nat→Bool) {xs : List Card} (p : xs.Perm (cards f))
    (win : 0<run f u (initial f) xs) : evidence f u 0 xs :=
  (suffix_sound f u (n f) 0 (by omega) (pos_n f) xs (fun a h => (valid_iff _ _).1 (p.mem_iff.1 h))
    (fun j _ hj => stock_root f p j hj) (successful_order f u p win) _ (Nat.le_refl _) win).2

end UnaryGarden.Compiler
