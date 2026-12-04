import UnaryEval
import UnaryOutcome

/-! A small proof language for concrete suited hands. An attack certificate lists
continuations for all matching replies. A defense certificate answers every attack.
Discarding complete suits is a sound upper bound in a regressive game. -/
namespace UnaryGarden.Cert
open SuitedGame GardenFormula

abbrev C := Nat × Nat
def same (a b : C) := a.1=b.1
abbrev W := @Wins C same (fun a b x => Eval.update a.2 b.2 x)

def picks : List α → List (α × List α)
  | [] => []
  | a::as => (a,as)::(picks as).map (fun t => (t.1,a::t.2))

theorem picks_iff {a : α} {xs rs : List α} : (a,rs)∈picks xs ↔ Pick a xs rs := by
  constructor
  · intro h
    induction xs generalizing rs with
    | nil => cases h
    | cons v vs ih =>
      rcases List.mem_cons.1 h with he|h
      · cases he; exact .head _
      · obtain ⟨⟨b,bs⟩,p,hv⟩ := List.mem_map.1 h
        cases hv; exact .tail _ (ih p)
  · intro h
    induction h with
    | head => exact .head _
    | tail b h ih => exact .tail _ (List.mem_map.2 ⟨_,ih,rfl⟩)

def replies (a : C) (ys : List C) := (picks ys).filter (fun t => t.1.1 == a.1)

theorem reply_iff : (b,br)∈replies a ys ↔ Pick b ys br ∧ same a b := by
  simp only [replies,List.mem_filter,picks_iff,beq_iff_eq,same]
  exact and_congr_right (fun _ => Eq.comm)

inductive Each (P : α → Prop) : List α → Prop
  | nil : Each P []
  | cons {a l} : P a → Each P l → Each P (a::l)

theorem Each.get {α : Type} {P : α→Prop} {xs : List α} (h : Each P xs) {a : α} (ha : a∈xs) : P a := by
  induction h with
  | nil => cases ha
  | cons h _ ih => rcases List.mem_cons.1 ha with rfl|hh; exact h; exact ih hh

theorem attack {xs ys : List C} {a ar x} (p : (a,ar)∈picks xs)
    (cert : Each (fun t : C × List C => W ar t.2 (Eval.update a.2 t.1.2 x)) (replies a ys)) :
    W xs ys x := .move (picks_iff.1 p) (fun b br hb he => cert.get (a:=(b,br)) (reply_iff.2 ⟨hb,he⟩))

theorem defense {xs ys : List C} {x : Nat} (nonempty : xs≠[])
    (cert : Each (fun t : C × List C => ∃ u∈replies t.1 ys,
        ¬W t.2 u.2 (Eval.update t.1.2 u.1.2 x)) (picks xs)) : ¬W xs ys x := by
  intro won
  cases won with
  | done => exact nonempty rfl
  | @move a xs ar ys x ha play =>
    obtain ⟨⟨b,br⟩,hh,no⟩ := cert.get (a:=(a,ar)) (picks_iff.2 ha)
    have ok := reply_iff.1 hh
    exact no (play b br ok.1 ok.2)

theorem end_loss : ¬W [] [] 0 := by
  intro h; cases h with | done z => omega | move p _ => cases p

theorem mono (h : W xs ys x) (le : x≤y) : W xs ys y := by
  induction h generalizing y with
  | done hz => exact .done (Nat.lt_of_lt_of_le hz le)
  | move ha _ ih =>
    apply Wins.move ha
    intro b br hb same
    apply ih b br hb same
    simp only [Eval.update_correct]
    exact round_mono _ _ le

def Regular (xs ys : List C) := (xs.map Prod.fst).Perm (ys.map Prod.fst) ∧
  xs.all (fun a => ys.all (fun b => a.1 != b.1 || decide (a.2 ≤ b.2))) = true

instance (xs ys : List C) : Decidable (Regular xs ys) := by unfold Regular; infer_instance

private theorem subhand {a : C} (ha : Pick a xs rs) : a∈xs ∧ ∀ t∈rs,t∈xs :=
  ⟨(pick_perm ha).mem_iff.2 (.head _),fun _ ht => (pick_perm ha).mem_iff.2 (.tail _ ht)⟩

private theorem regular_next (h : Regular xs ys) (p : Pick a xs ar) (q : Pick b ys br)
    (eq : same a b) : Regular ar br := by
  obtain ⟨pa,le⟩ := h
  have i := (pick_perm p).map Prod.fst
  have j := (pick_perm q).map Prod.fst
  simp only [List.map_cons] at i j
  change a.1=b.1 at eq
  rw [←eq] at j
  refine ⟨(i.symm.trans (pa.trans j)).cons_inv,?_⟩
  simpa only [List.all_eq_true] using (fun a ha b hb =>
    (List.all_eq_true.1 (List.all_eq_true.1 le a ((subhand p).2 _ ha)) b ((subhand q).2 _ hb)))

private theorem filter_pick (f : α→Bool) {a : α} (h : Pick a xs rs) :
    (f a=true → Pick a (xs.filter f) (rs.filter f)) ∧
    (f a=false → xs.filter f=rs.filter f) := by
  induction h with
  | head => constructor <;> intro hv <;> simp [hv,Pick.head]
  | tail b h ih =>
    cases eq : f b <;> simp [eq]
    · exact ih
    · exact ⟨fun ha => .tail _ (ih.1 ha),ih.2⟩

private theorem lift_pick (f : α→Bool) {b : α} {ys br} (h : Pick b (ys.filter f) br) :
    ∃ bs, Pick b ys bs ∧ bs.filter f=br := by
  induction ys generalizing br with
  | nil => cases h
  | cons c cs ih =>
    cases hc : f c with
    | false =>
      simp [hc] at h
      obtain ⟨bs,p,rfl⟩ := ih h
      exact ⟨c::bs,.tail _ p,by simp [hc]⟩
    | true =>
      simp [hc] at h
      cases h with
      | head => exact ⟨_,.head _,rfl⟩
      | tail _ p =>
        obtain ⟨bs,q,rfl⟩ := ih p
        exact ⟨c::bs,.tail _ q,by simp [hc]⟩

/-- Erasing complete suits makes a regressive game at least as easy for Left. -/
theorem project (keep : Nat→Bool) {xs ys : List C} (reg : Regular xs ys)
    (won : W xs ys x) : W (xs.filter (fun a => keep a.1)) (ys.filter (fun b => keep b.1)) x := by
  induction won with
  | done h => exact .done h
  | @move a xs ar ys x p play ih =>
    let f := fun a : C => keep a.1
    cases ha : keep a.1 with
    | true =>
      apply Wins.move ((filter_pick f p).1 ha)
      intro b filtered hb eq
      obtain ⟨br,q,rfl⟩ := lift_pick f hb
      exact ih b br q eq (regular_next reg p q eq)
    | false =>
      have hm : a.1∈ys.map Prod.fst := reg.1.mem_iff.1 (List.mem_map.2 ⟨a,(subhand p).1,rfl⟩)
      obtain ⟨b,hb,he⟩ := List.mem_map.1 hm
      have eq : same a b := he.symm
      have q := pick_erase hb
      have hw := ih b _ q eq (regular_next reg p q eq)
      have hle := List.all_eq_true.1 (List.all_eq_true.1 reg.2 a (subhand p).1) b hb
      simp [he] at hle
      have low : Eval.update a.2 b.2 x ≤ x := by
        rw [Eval.update_correct]; exact XorBounds.matching_reply _ _ _ hle
      change W (xs.filter f) (ys.filter f) x
      rw [(filter_pick f p).2 ha,(filter_pick f q).2 (show keep b.1=false by rw [he,ha])]
      exact mono hw low

def keepSuits (ss : List Nat) (xs : List C) := xs.filter (fun a => ss.contains a.1)

theorem trim {xs ys : List C} (ss : List Nat) (reg : Regular xs ys)
    (no : ¬W (keepSuits ss xs) (keepSuits ss ys) x) : ¬W xs ys x :=
  fun h => no (project (fun i => ss.contains i) reg h)


def pack (d : Nat) (a : C) : Card d :=
  ⟨a.1,⟨a.2 % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

theorem pack_correct {xs ys : List C} (hp : ∀ a∈xs, a.2<2^d) (hq : ∀ b∈ys, b.2<2^d) :
    W xs ys x ↔ Suited (xs.map (pack d)) (ys.map (pack d)) x := by
  apply wins_map (pack d) (pack d) _ _ _ _ (fun a => a.2<2^d) _ xs ys hp hq
  intro a b ha hb
  exact ⟨Iff.rfl, fun x => by simp [pack,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Eval.update_correct,round]⟩

private theorem count_pack (xs : List C) (k d : Nat) :
    count k (xs.map (pack d)) = (xs.map Prod.fst).count k := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,count,ih,List.count_cons,pack,hit]
    by_cases h : a.1=k <;> simp [h,Ne.symm,Nat.add_comm]

def draw (w d h z : Nat) (xs ys : List C) :=
  Physical.garden w h z (xs.map (pack d)) (ys.map (pack d))

def payloadOK (w d : Nat) (xs : List C) :=
  xs.all fun a => decide (a.1<2^w ∧ a.2<2^d)

def tallOK (w d h : Nat) (left : Bool) (xs : List C) :=
  xs.all fun a => decide (2*Tags.mask w (pack d a)+(if left then 0 else 1)<2^h)

/-- Concrete proof certificates link to the complete physical move relation. -/
theorem draw_correct {w d h z : Nat} {xs ys : List C} (reg : Regular xs ys)
    (l : payloadOK w d xs=true) (r : payloadOK w d ys=true) (pos : 0<z) (seed : z<2^d)
    (sh : 2*z<2^h) (lx : tallOK w d h true xs=true) (ry : tallOK w d h false ys=true) :
    W xs ys z ↔ NormalGarden.Win (draw w d h z xs ys) := by
  have lok (a : C) (ha : a∈xs) : a.1<2^w ∧ a.2<2^d := of_decide_eq_true (List.all_eq_true.1 l a ha)
  have rok (a : C) (ha : a∈ys) : a.1<2^w ∧ a.2<2^d := of_decide_eq_true (List.all_eq_true.1 r a ha)
  apply (pack_correct (fun a ha => (lok a ha).2) (fun a ha => (rok a ha).2)).trans
  refine Physical.garden_equiv ?_ ?_ ?_ ?_ pos seed sh ?_ ?_
  · intro k; rw [count_pack,count_pack]; exact (reg.1.count_eq k).symm
  · intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha; exact (lok b hb).1
  · intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha; exact (rok b hb).1
  · simpa using reg.1.length_eq
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hv
    obtain ⟨a,hmember,rfl⟩ := List.mem_map.1 ha
    exact of_decide_eq_true (List.all_eq_true.1 lx a hmember)
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hv
    obtain ⟨a,hmember,rfl⟩ := List.mem_map.1 ha
    exact of_decide_eq_true (List.all_eq_true.1 ry a hmember)

theorem right_starts {p : NormalGarden.Position} (t : Nat) (tall : t∈p.own)
    (higher : p.opposite.all (fun a => decide (a<t))=true) (len : p.own.length=p.opposite.length) :
    NormalGarden.Win (GardenQBF.flip p) :=
  NormalGarden.cuts_win (NormalGarden.tall_cuts t tall
    (fun a ha => of_decide_eq_true (List.all_eq_true.1 higher a ha)) len _) len

/-- Every nonempty regular pair of suited hands gives an ordinary garden
where Right wins first, and Left wins first exactly when the suited game is won.
"Regular" means balanced suits and a weakly larger reply bound in each suit. -/
theorem promised_geometry {w d z : Nat} {xs ys : List C} (reg : Regular xs ys)
    (nonempty : ys≠[]) (lx : payloadOK w d xs=true) (ry : payloadOK w d ys=true)
    (pos : 0<z) (small : z<2^d) :
    let g := draw w d (Physical.field w d) z xs ys
    (W xs ys z ↔ NormalGarden.Win g) ∧ NormalGarden.Win (GardenQBF.flip g) ∧
    g.own.length=g.opposite.length ∧ ∃ t∈g.own, ∀ v∈g.opposite,v<t := by
  let h := Physical.field w d
  let g := draw w d h z xs ys
  have lok (a : C) (ha : a∈xs) : a.1<2^w ∧ a.2<2^d := of_decide_eq_true (List.all_eq_true.1 lx a ha)
  have rok (a : C) (ha : a∈ys) : a.1<2^w ∧ a.2<2^d := of_decide_eq_true (List.all_eq_true.1 ry a ha)
  have seed : 2*z<2^h := Physical.seed_bound w small
  have left : W xs ys z ↔ NormalGarden.Win g := by
    apply draw_correct reg lx ry pos small seed
    · apply List.all_eq_true.2; intro a ha; apply decide_eq_true
      have hh := Physical.space_bound (pack d a) (w:=w) (lok a ha).1
      change 2*Tags.mask w (pack d a)+0<2^(Physical.field w d); omega
    · apply List.all_eq_true.2; intro b hb; exact decide_eq_true (Physical.space_bound (pack d b) (w:=w) (rok b hb).1)
  have equal : g.own.length=g.opposite.length := by
    have hh := reg.1.length_eq
    simpa [g,draw,Physical.garden,BareWrapper.liftHand,Physical.redBase,Physical.blueBase] using hh.symm
  have blue (b : C) (hb : b∈ys) : 2^h+(2*Tags.mask w (pack d b)+1)∈g.own := by
    apply List.Mem.tail
    exact List.mem_map.2 ⟨_,List.mem_map.2 ⟨_,List.mem_map.2 ⟨_,hb,rfl⟩,rfl⟩,rfl⟩
  have above (v : Nat) (hv : v∈g.opposite) : ∃ j∈g.own,v<j := by
    rcases List.mem_cons.1 hv with rfl|big
    · obtain ⟨b,hb⟩ : ∃ b,b∈ys := by cases ys with | nil => contradiction | cons b bs => exact ⟨b,.head _⟩
      exact ⟨_,blue b hb,by omega⟩
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.1 big
      obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hk
      obtain ⟨a,mem,rfl⟩ := List.mem_map.1 hc
      have hm := reg.1.mem_iff.1 (List.mem_map.2 (show ∃ x∈xs, Prod.fst x=a.1 from ⟨a,mem,rfl⟩))
      obtain ⟨b,hb,same⟩ := List.mem_map.1 hm
      have le := List.all_eq_true.1 (List.all_eq_true.1 reg.2 a mem) b hb
      simp [same] at le
      have maskle : Tags.mask w (pack d a) ≤ Tags.mask w (pack d b) := by
        simp [Tags.mask,pack,XorBounds.block,same,Nat.mod_eq_of_lt (lok a mem).2,
          Nat.mod_eq_of_lt (rok b hb).2, le]
      exact ⟨_,blue b hb,by omega⟩
  obtain ⟨t,ht,maximal⟩ := Physical.maximum 0 (BareWrapper.liftHand h (Physical.blueBase w (ys.map (pack d))))
  have maxG : ∀ b∈g.own,b≤t := maximal
  have tallest (v : Nat) (hv : v∈g.opposite) : v<t := by
    obtain ⟨b,hb,lt⟩ := above v hv
    exact Nat.lt_of_lt_of_le lt (maxG b hb)
  exact ⟨left,right_starts t ht (List.all_eq_true.2 (fun v hv => decide_eq_true (tallest v hv))) equal,
    equal,t,ht,tallest⟩

theorem promised_outcomes {w d z : Nat} {xs ys : List C} (reg : Regular xs ys)
    (nonempty : ys≠[]) (lx : payloadOK w d xs=true) (ry : payloadOK w d ys=true)
    (pos : 0<z) (small : z<2^d) :
    let g := draw w d (Physical.field w d) z xs ys
    (W xs ys z ↔ NormalGarden.Win g) ∧ NormalGarden.Win (GardenQBF.flip g) := by
  have h := promised_geometry reg nonempty lx ry pos small
  exact ⟨h.1,h.2.1⟩

end UnaryGarden.Cert
