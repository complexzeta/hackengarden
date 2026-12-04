import UnarySuits

/-! Converting a bounded suited game to actual unit flowers, and deciding P. -/
namespace UnaryGarden.Physical
open XorBounds SuitedGame GardenFormula NormalGarden BareWrapper Tags

def redBase (w : Nat) (xs : List (Card d)) := xs.map (fun a => 2*mask w a)
def blueBase (w : Nat) (ys : List (Card d)) := ys.map (fun b => 2*mask w b+1)
def garden (w h z : Nat) (xs ys : List (Card d)) : Position :=
  ⟨2*z :: liftHand h (redBase w xs), 0 :: liftHand h (blueBase w ys), []⟩

private theorem double_extreme_iff {p q : α → Nat} {xs ys : List α} {x : Nat} :
    Extreme (fun a => 2*p a) (fun b => 2*q b+1) xs ys (2*x) ↔ Extreme p q xs ys x := by
  generalize hn : ys.length = n
  induction n using Nat.strongRecOn generalizing xs ys x with
  | ind n ih =>
    constructor
    · intro hw
      cases hw with
      | done hz => exact .done (by omega)
      | move ha replies =>
        apply Wins.move ha
        intro b br hb _
        have h := replies b br hb trivial
        simp only [separate_parity] at h
        have hl := hb.length
        exact (ih br.length (by omega) rfl).1 h
    · intro hw
      cases hw with
      | done hz => exact .done (by omega)
      | move ha replies =>
        apply Wins.move ha
        intro b br hb _
        simp only [separate_parity]
        have hl := hb.length
        exact (ih br.length (by omega) rfl).2 (replies b br hb trivial)

theorem tagged_equiv {xs ys : List (Card d)} (bal : Balanced xs ys) (fx : Fits w xs)
    (fy : Fits w ys) (hz : z < 2^d) :
    Suited xs ys z ↔ X (redBase w xs) (blueBase w ys) (2*z) := by
  apply (Tags.suit_equivalence bal fx fy hz).symm.trans
  apply double_extreme_iff.symm.trans
  apply wins_map (fun a => 2*mask w a) (fun b => 2*mask w b+1) _ _ _ _ (fun _ => True)
  · intros; exact ⟨Iff.rfl,fun _ => rfl⟩
  · intros; trivial
  · intros; trivial

theorem separation {xs ys : List (Card d)} (positive : 0<z) (hz : 2*z<2^h) :
    Disjoint (garden w h z xs ys).opposite (garden w h z xs ys).own := by
  intro p hp q hq
  rcases List.mem_cons.1 hp with rfl|hp <;> rcases List.mem_cons.1 hq with rfl|hq
  · omega
  · obtain ⟨v,_,rfl⟩ := List.mem_map.1 hq; omega
  · obtain ⟨v,_,rfl⟩ := List.mem_map.1 hp; have := Nat.two_pow_pos h; omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.1 hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.1 hj
    omega

theorem garden_equiv {xs ys : List (Card d)} (bal : Balanced xs ys) (fx : Fits w xs)
    (fy : Fits w ys) (len : xs.length=ys.length) (positive : 0<z) (hz : z < 2^d)
    (seed : 2*z < 2^h) (red : Small h (redBase w xs)) (blue : Small h (blueBase w ys)) :
    Suited xs ys z ↔ Win (garden w h z xs ys) := by
  have size : (garden w h z xs ys).opposite.length=(garden w h z xs ys).own.length := by
    simp [garden,liftHand,redBase,blueBase,len]
  exact (tagged_equiv bal fx fy hz).trans ((zero_start_iff red blue seed).symm.trans
    (legal_iff_extreme.symm.trans ((full_iff_cuts _ _ [] size (separation positive seed)).symm)))

/-- Width sufficient for both the doubled bounds and the seed. -/
def field (w d : Nat) := d+w+w+2

theorem field_size (w d : Nat) : 2^(field w d) = 4*(2^d)*(2^w)*(2^w) := by
  simp [field,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem space_bound (a : Card d) (fit : a.suit<2^w) : 2*mask w a+1 < 2^(field w d) := by
  have hc := code_bound fit
  have hh := Nat.mul_le_mul_left (2^d) (show code w a.suit+1 ≤ 2*(2^w)*(2^w) by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hh
  have prod : 2^d*(2*(2^w)*(2^w)) = 2*(2^d*(2^w)*(2^w)) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [prod] at hh
  rw [field_size]
  simp only [mask,block,Nat.mul_assoc]
  have payload := a.payload.isLt
  simp only [Nat.mul_assoc] at hh
  omega

theorem seed_bound (w : Nat) {d z : Nat} (h : z<2^d) : 2*z < 2^(field w d) := by
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (show d+1 ≤ field w d by unfold field; omega)
  rw [Nat.pow_succ] at hh
  omega

/-- The complete suit-to-physical simulation at an explicit width. The largest
stem has at most twice (4 times the payload-base times the square of the label-base) edges. -/
theorem bounded_garden_equiv {xs ys : List (Card d)} (bal : Balanced xs ys) (fx : Fits w xs)
    (fy : Fits w ys) (len : xs.length=ys.length) (pos : 0<z) (hz : z<2^d) :
    Suited xs ys z ↔ Win (garden w (field w d) z xs ys) := by
  apply garden_equiv bal fx fy len pos hz (seed_bound w hz)
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hv
    have h := space_bound a (fx a ha); omega
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hv
    exact space_bound a (fy a ha)

theorem height_bound {xs ys : List (Card d)} (fx : Fits w xs) (fy : Fits w ys) (hz : z<2^d)
    {v : Nat} (h : v∈(garden w (field w d) z xs ys).opposite ∨
                     v∈(garden w (field w d) z xs ys).own) :
    v+1 ≤ 2*(4*(2^d)*(2^w)*(2^w)) := by
  rw [←field_size]
  rcases h with ha|hb
  · rcases List.mem_cons.1 ha with rfl|hm
    · have := seed_bound w hz; omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hm
      obtain ⟨a,hcard,rfl⟩ := List.mem_map.1 hy
      have := space_bound a (fx a hcard); omega
  · rcases List.mem_cons.1 hb with rfl|hm
    · have := Nat.two_pow_pos (field w d); omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hm
      obtain ⟨a,hcard,rfl⟩ := List.mem_map.1 hy
      have := space_bound a (fy a hcard); omega

/-- An exact test for losing as either starting player in arbitrary unit-flower gardens. -/
def isP (ps bs heaps : List Nat) : Bool :=
  let r := prune ps bs
  r.1.isEmpty && r.2.isEmpty && decide (nim heaps = 0)
theorem maximum (a : Nat) (as' : List Nat) : ∃ p ∈ a::as', ∀ b∈a::as',b≤p := by
  induction as' generalizing a with
  | nil => exact ⟨a,.head _,by simp⟩
  | cons t ts ih =>
    obtain ⟨p,hp,top⟩ := ih t
    by_cases h : a≤p
    · exact ⟨p,.tail _ hp,by intro b hb; rcases List.mem_cons.1 hb with rfl|hc; exact h; exact top _ hc⟩
    · exact ⟨a,.head _,by intro b hb; rcases List.mem_cons.1 hb with rfl|hc; omega; have := top b hc; omega⟩


theorem reduced_P {ps bs : List Nat} (dis : Disjoint ps bs) (hs : List Nat) :
    (¬Win ⟨ps,bs,hs⟩ ∧ ¬Win ⟨bs,ps,hs⟩) ↔ ps=[] ∧ bs=[] ∧ nim hs=0 := by
  constructor
  · rintro ⟨left,right⟩
    have len : ps.length=bs.length := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt; intro h; exact right (more_wins _ h)
      · apply Nat.le_of_not_lt; intro h; exact left (more_wins _ h)
    cases ps with
    | nil =>
      cases bs with
      | nil => exact ⟨rfl,rfl,Classical.byContradiction (fun h => left ((bare_wins _).2 h))⟩
      | cons => simp at len
    | cons p ps =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
        obtain ⟨a,ha,ma⟩ := maximum p ps
        obtain ⟨c,hc,mc⟩ := maximum b bs
        have ne := dis a ha c hc
        by_cases h : c<a
        · exact False.elim (left (cuts_win (tall_cuts a ha (fun i hi => Nat.lt_of_le_of_lt (mc i hi) h) len _) len))
        · exact False.elim (right (cuts_win (tall_cuts c hc (fun i hi => Nat.lt_of_le_of_lt (ma i hi) (by omega)) len.symm _) len.symm))
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨fun win => (bare_wins _).1 win h, fun win => (bare_wins _).1 win h⟩

theorem isP_correct (ps bs hs : List Nat) : isP ps bs hs=true ↔
    ¬Win ⟨ps,bs,hs⟩ ∧ ¬Win ⟨bs,ps,hs⟩ := by
  obtain ⟨dis,fs,pa,pb⟩ := prune_spec ps bs
  have flipped : Win ⟨bs,ps,hs⟩ ↔ Win ⟨(prune ps bs).2,(prune ps bs).1,hs⟩ :=
    cancel_pairs ⟨fs,[],pb,pa,by simp⟩
  rw [prune_equiv ps bs hs,flipped,reduced_P dis hs]
  simp [isP,and_assoc]

end UnaryGarden.Physical
