import UnarySchedule

/-! A single winning strategy is followed against every fixed assignment of
the universal variables. The response map permutes each remaining pair of
universal cards, including when the marker is played first. -/
namespace UnaryGarden.Compiler
open SuitedGame GardenFormula

def reply (f : Input) (u : Nat→Bool) : Card→Card
  | .var i b => if allQ f i then .var i (if b then u i else !(u i)) else .var i b
  | a => a

theorem reply_group (f : Input) (u : Nat→Bool) (a : Card) : group (reply f u a)=group a := by
  cases a with
  | gate | clause => rfl
  | var i b => cases h : allQ f i <;> simp [reply,h,group]

theorem reply_perm (f : Input) (u : Nat→Bool) : ((cards f).map (reply f u)).Perm (cards f) := by
  have d (i k : Nat) : ((deck f i k).map (reply f u)).Perm (deck f i k) := by
    induction k generalizing i with
    | zero => exact .nil
    | succ k ih =>
      have v : ((variables f i).map (reply f u)).Perm (variables f i) := by
        cases h : allQ f i <;> cases hu : u i <;> simp [variables,reply,h,hu]
        exact .swap _ _ _
      have hh := v.append (ih (i+1))
      simpa [deck,reply,List.map_append] using (((hh.cons (.gate (3*i+2))).cons (.gate (3*i+1))).cons (.gate (3*i)))
  have a := (d 0 (n f)).append_right ((List.range f.cs.length).map Card.clause)
  simpa [cards,List.map_map,Function.comp_def,reply] using a

inductive Strategy where
  | endGame
  | attack (a : Card) (more : Card→Strategy)

inductive Executes (f : Input) : Strategy → List Card → List Card → Nat → Prop
  | done {x} : 0<x → Executes f .endGame [] [] x
  | move {a xs rest ys x next} : Pick a xs rest →
      (∀ b∈ys, group a=group b → Executes f (next b) rest (ys.erase b) (update f a b x)) →
      Executes f (.attack a next) xs ys x

theorem extract {f : Input} (win : RW f xs ys x) : ∃ t, Executes f t xs ys x := by
  classical
  induction win with
  | done h => exact ⟨_,.done h⟩
  | @move a xs rest ys x p _ ih =>
    let ok (b : Card) := b∈ys ∧ group a=group b
    have ex (b : Card) (hb : ok b) := ih b (ys.erase b) (pick_erase hb.1) hb.2
    let next (b : Card) := if h : ok b then Classical.choose (ex b h) else Strategy.endGame
    refine ⟨_,Executes.move (next:=next) p ?_⟩
    intro b mem same
    have h : ok b := ⟨mem,same⟩
    simpa [next,h] using Classical.choose_spec (ex b h)

def history (f : Input) (u : Nat→Bool) : Strategy → List Card
  | .endGame => []
  | .attack a more => a :: history f u (more (reply f u a))

def run (f : Input) (u : Nat→Bool) (x : Nat) : List Card → Nat
  | [] => x
  | a::as => run f u (update f a (reply f u a) x) as

theorem run_append (f : Input) (u : Nat→Bool) (x : Nat) (xs ys : List Card) :
    run f u x (xs++ys)=run f u (run f u x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => exact ih _

theorem strategy_run {f : Input} (u : Nat→Bool) {t xs ys x} (h : Executes f t xs ys x)
    (pm : (xs.map (reply f u)).Perm ys) :
    (history f u t).Perm xs ∧ 0<run f u x (history f u t) := by
  induction h with
  | done h => exact ⟨.nil,h⟩
  | @move a xs rest ys x next p _ ih =>
    have perm := pick_perm p
    have pm' := (perm.map (reply f u)).symm.trans pm
    have legal := pm'.mem_iff.1 (.head _)
    have tail := ih _ legal (reply_group _ _ _).symm (pm'.trans (List.perm_cons_erase legal)).cons_inv
    exact ⟨(tail.1.cons a).trans perm.symm,tail.2⟩

def key : Card → Option Nat
  | .gate k => some k
  | _ => none

theorem gates_deck (f : Input) (i k : Nat) : (deck f i k).filterMap key=List.range' (3*i) (3*k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have empty : (variables f i).filterMap key=[] := by cases h : allQ f i <;> simp [variables,h,key]
    simp [deck,List.filterMap_append,empty,key,ih,Nat.mul_succ,List.range'_succ,Nat.add_assoc]

theorem gates_cards (f : Input) : (cards f).filterMap key=List.range (count f) := by
  have h (js : List Nat) : (cls js).filterMap key=[] := by induction js <;> simp_all [cls,key]
  change ((deck f 0 (n f))++cls (List.range f.cs.length)).filterMap key=_
  rw [List.filterMap_append,gates_deck,h,List.append_nil,List.range_eq_range']
  rfl

inductive Ordered (f : Input) : Nat → List Card → Nat → Prop
  | nil (k) : Ordered f k [] k
  | gate {k xs t} : Ordered f (k+1) xs t → Ordered f k (.gate k::xs) t
  | var {k i b xs t} : k/3=i → k%3≠1 → Ordered f k xs t → Ordered f k (.var i b::xs) t
  | clause {k j xs t} : k%3=1 → Ordered f k xs t → Ordered f k (.clause j::xs) t

theorem Ordered.append {f : Input} {n : Nat} (h : Ordered f k as m) (g : Ordered f m bs n) :
    Ordered f k (as++bs) n := by
  induction h with
  | nil => exact g
  | gate _ ih => exact .gate (ih g)
  | var h₁ h₂ _ ih => exact .var h₁ h₂ (ih g)
  | clause h _ ih => exact .clause h (ih g)

def action (f : Input) : Card → Clock.Action
  | .gate j => .gate (stage f j) (stage f (j+1))
  | .var i _ => .guard (Guards.variableMask (idWidth f) i)
  | .clause _ => .guard 2

def paired (f : Input) (u : Nat→Bool) (a : Card) : Finish.Move :=
  ⟨bound f true a,bound f false (reply f u a),action f a⟩

theorem numerical_run (f : Input) (u : Nat→Bool) (x : Nat) (as : List Card) :
    Finish.play x (as.map (paired f u))=run f u x as := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => exact ih _

theorem keys_action (f : Input) (xs : List Card) : Clock.gates (xs.map (action f))=
    (xs.filterMap key).map (fun j => (stage f j,stage f (j+1))) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases a <;> simp [action,Clock.gates,key,ih]

theorem chain (f : Input) (k : Nat) (bound : k<count f) : Clock.Chain (clockWidth f) (stage f 0)
    ((List.range k).map (fun j => (stage f j,stage f (j+1)))) (stage f k) := by
  induction k with
  | zero => exact .start (show stage f 0≤top _ by unfold top; have := stage_fit f 0; omega) (stage_odd _ _)
  | succ k ih =>
    rw [List.range_succ,List.map_append]
    exact .extend (ih (by omega)) (stage_lt f (by omega) bound) (stage_odd _ _)

theorem stage_inj (f : Input) {k j : Nat} (hk : k<count f) (hj : j<count f) (eq : stage f k=stage f j) : k=j := by
  by_cases lt : k<j
  · have := stage_lt f lt hj; omega
  · by_cases gt : j<k
    · have := stage_lt f gt hk; omega
    · omega

theorem stage_order {f : Input} {xs : List Card} (k : Nat) (hk : k<count f)
    (valid : ∀ a∈xs,Valid f a ∧ a≠.gate (count f-1))
    (timed : Clock.OnTime (stage f k) (xs.map (action f)) (stage f (count f-1))) :
    Ordered f k xs (count f-1) := by
  have npos := count_pos f
  induction xs generalizing k with
  | nil =>
    have empty {v w : Nat} (h : Clock.OnTime v [] w) : v=w := by cases h; rfl
    rw [stage_inj f (j:=count f-1) hk (by omega) (empty timed)]
    exact .nil _
  | cons a as ih =>
    have va := valid a (.head _)
    have tail := fun z hz => valid z (.tail a hz)
    cases a with
    | gate j =>
      change Clock.OnTime (stage f k) (.gate (stage f j) (stage f (j+1))::_) _ at timed
      have unpack {v s t w : Nat} {as : List Clock.Action} (h : Clock.OnTime v (.gate s t::as) w) :
          v=s ∧ Clock.OnTime t as w := by cases h with | gate h => exact ⟨rfl,h⟩
      have e := unpack timed
      obtain rfl := stage_inj f hk va.1 e.1
      apply Ordered.gate
      have ne : k≠count f-1 := fun h => va.2 (by rw [h])
      exact ih (k+1) (by omega) tail e.2
    | var i b =>
      have unpack {v g w : Nat} {as : List Clock.Action} (h : Clock.OnTime v (.guard g::as) w) :
          v &&& g=0 ∧ Clock.OnTime v as w := by cases h with | guard hd h => exact ⟨hd,h⟩
      have e := unpack timed
      have hi := va.1.1
      have s := (Guards.fits_variable (rank:=count f-k) (read:=(k%3==1))
        (show k/3<2^(idWidth f) by exact Nat.lt_trans (show k/3<n f by unfold count at hk; omega) Nat.lt_log2_self)
        (show i<2^(idWidth f) by exact Nat.lt_trans hi Nat.lt_log2_self)).1 e.1
      exact .var s.1 (by simpa using s.2) (ih k hk tail e.2)
    | clause j =>
      have unpack {v g w : Nat} {as : List Clock.Action} (h : Clock.OnTime v (.guard g::as) w) :
          v &&& g=0 ∧ Clock.OnTime v as w := by cases h with | guard hd h => exact ⟨hd,h⟩
      have e := unpack timed
      have s := (Guards.fits_clause _ _ _ _).1 e.1
      exact .clause (by simpa using s) (ih k hk tail e.2)


open XorBounds

theorem regressive (f : Input) (u : Nat→Bool) {xs : List Card} (v : ∀ a∈xs,Valid f a) (x : Nat) :
    run f u x xs≤x := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    exact Nat.le_trans (ih (fun z hz => v z (.tail _ hz)) _)
      (matching_reply _ _ _ (Nat.le_of_lt (bound_strict f (v _ (.head _)) (reply_group _ _ _).symm)))

theorem implements (f : Input) (u : Nat→Bool) (a : Card) (ne : a≠.gate (count f-1)) :
    Finish.Implements (clockWidth f) (lowWidth f) (paired f u a) := by
  cases a with
  | gate k =>
    have h : k≠count f-1 := fun e => ne (by rw [e])
    simp [Finish.Implements,paired,action,bound,reply,h,block_div _ _ _ (gateLow_fit _ _ _)]
  | clause j =>
    exact ⟨block_div _ _ _ (low_fit f (r:=0) (mask_fit f j) (by decide)),
      block_div _ _ _ (low_fit f (r:=1) (mask_fit f j) (by decide))⟩
  | var i b =>
    cases h : allQ f i <;> simp only [reply,h,if_false,if_true,Bool.false_eq_true,paired,Finish.Implements,action]
    all_goals constructor <;> apply block_div <;> apply adminLow_fit

theorem successful_order (f : Input) (u : Nat→Bool) {xs : List Card}
    (p : xs.Perm (cards f)) (win : 0<run f u (initial f) xs) :
    Ordered f 0 xs (count f) := by
  let last := count f-1
  have pos := count_pos f
  have eq : count f=last+1 := by dsimp [last]; omega
  have v (a) (h : a∈xs) : Valid f a := (valid_iff f a).1 (p.mem_iff.1 h)
  have mem : Card.gate last∈xs := p.mem_iff.2 ((valid_iff f _).2 (show last<count f by omega))
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  rw [run_append] at win
  simp only [run,update,reply,bound,last,if_true,Bool.false_eq_true,if_false] at win
  have vp (a) (h : a∈pre) := v a (List.mem_append_left _ h)
  have vs (a) (h : a∈post) := v a (List.mem_append_right _ (.tail _ h))
  have initialFit := score_fit f 0 (start_fit f 0) (by decide : 2<4)
  have thFit := score_fit f (count f-1) (end_fit f (n f-1)) (by decide : 2<4)
  have small := regressive f u vp (initial f)
  have ii : initial f≤top (depth f) := by unfold initial top; omega
  have tt : threshold f≤top (depth f) := by unfold threshold top; omega
  rw [terminal_gate (full_size f) tt (by omega)] at win
  have meets : threshold f≤run f u (initial f) pre := by
    by_cases h : threshold f≤run f u (initial f) pre
    · exact h
    · rw [if_neg h] at win; have b := regressive f u vs 0; omega
  rw [if_pos meets] at win
  have empty : post=[] := by
    cases post with
    | nil => rfl
    | cons a as =>
      change 0<run f u (round _ _ 1) as at win
      rw [kills_small (bound_strict f (vs a (.head _)) (reply_group _ _ _).symm) (Nat.le_refl 1)] at win
      have b := regressive f u (fun z hz => vs z (.tail _ hz)) 0
      omega
  subst post
  have perm := p.filterMap key
  rw [gates_cards,eq,List.range_succ,List.filterMap_append] at perm
  have ord : (pre.filterMap key).Perm (List.range last) := (List.perm_append_right_iff [last]).1 perm
  have no (a) (h : a∈pre) : a≠.gate last := by
    rintro rfl
    have hh : last∈pre.filterMap key := List.mem_filterMap.2 ⟨_,h,rfl⟩
    exact (Nat.lt_irrefl _) (List.mem_range.1 (ord.mem_iff.1 hh))
  have valid : Clock.AllValid (clockWidth f) (pre.map (action f)) := by
    intro m hm; obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hm
    cases a with
    | clause | var => trivial
    | gate j =>
      have ne : j≠last := fun e => no _ ha (by rw [e])
      have b : j<count f := vp _ ha
      exact ⟨stage_lt f (by omega) (by omega),by unfold top; have := stage_fit f j; omega⟩
  have high : threshold f/2^(lowWidth f) ≤ run f u (initial f) pre/2^(lowWidth f) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_trans (Nat.div_mul_le_self _ _) meets)
  have proj := Finish.play_high (clockWidth f) (lowWidth f) (initial f) (pre.map (paired f u))
    (by intro m hm; obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hm; exact implements _ _ _ (no a ha))
  rw [numerical_run] at proj
  rw [proj] at high
  rw [show threshold f/2^(lowWidth f)=stage f last from score_low f (end_fit f _) (by decide : 2<4),
    show initial f/2^(lowWidth f)=stage f 0 from score_low f (start_fit f _) (by decide : 2<4)] at high
  simp only [List.map_map,Function.comp_def,paired] at high
  have timed := (Clock.clock_rigidity (chain f last (by omega)) _ valid (by rw [keys_action]; exact ord.map _) high).1
  have ordPre := stage_order 0 pos (fun a h => ⟨vp a h,no a h⟩) timed
  exact ordPre.append (.gate (show Ordered f (last+1) [] (count f) by rw [←eq]; exact .nil _))

end UnaryGarden.Compiler
