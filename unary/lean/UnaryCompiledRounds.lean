import UnaryCompiler

namespace UnaryGarden.Compiler
open XorBounds Cover Words GardenFormula SuitedGame

def update (f : Input) (a b : Card) := round (bound f true a) (bound f false b)
abbrev RW (f : Input) := @Wins Card (fun a b => group a=group b) (update f)

theorem full_size (f : Input) : 0<depth f := by unfold depth lowWidth; omega
theorem count_pos (f : Input) : 0<count f := by have := pos_n f; unfold count; omega

theorem block_order {d h g a b : Nat} (small : a<2^d) (lt : h<g) :
    block d h a<block d g b := by
  have mul := Nat.mul_le_mul_left (2^d) (show h+1≤g by omega)
  simp only [Nat.mul_add,Nat.mul_one] at mul
  unfold block; omega

theorem score_low (f : Input) {k s r : Nat} (hs : s<2^(dataWidth f)) (hr : r<4) :
    score f k s r/2^(lowWidth f)=stage f k := block_div _ _ _ (low_fit f hs hr)

theorem score_pos (f : Input) (k s : Nat) : 1<score f k s 2 := by unfold score block; omega

theorem group_match {a b : Card} (eq : group a=group b) :
    (a=b) ∨ ∃ i x y, a=.var i x ∧ b=.var i y := by
  cases a <;> cases b <;> simp_all [group] <;> omega

theorem bound_strict (f : Input) {a b : Card} (va : Valid f a) (eq : group a=group b) :
    bound f true a < bound f false b := by
  rcases group_match eq with rfl|⟨i,x,y,rfl,rfl⟩
  · cases a with
    | gate k =>
      simp only [bound,if_true,Bool.false_eq_true,if_false]
      split
      next _ =>
        have size := score_fit f (count f-1) (end_fit f (n f-1)) (by decide : 2<4)
        have pos := score_pos f (count f-1) (endData f (n f-1))
        unfold threshold top; omega
      next ne =>
        change k<count f at va
        have lt := stage_lt f (a:=k) (b:=k+1) (by omega) (by omega)
        have cap := stage_fit f k
        exact block_order (gateLow_fit _ _ _) (by unfold top; omega)
    | clause j => simp [bound,block]
    | var i u =>
      have hi := va.1
      have hn := sign_pos f hi u
      have even := even_word (rows f) (i,u)
      change sign f i u % 2=0 at even
      have alt := positive_larger (rows f) i
      change sign f i false<sign f i true at alt
      simp only [bound]; cases allQ f i <;> cases u <;> simp_all [block] <;> omega
  · have hi := va.1
    have hn := sign_pos f hi y
    have even := even_word (rows f) (i,y)
    change sign f i y % 2=0 at even
    have alt := positive_larger (rows f) i
    change sign f i false<sign f i true at alt
    cases h : allQ f i <;> cases x <;> simp [bound,h,block] <;> omega

theorem compiled_promise (f : Input) :
    (RW f (cards f) (cards f) (initial f) ↔ NormalGarden.Win (garden f)) ∧
      NormalGarden.Win (GardenQBF.flip (garden f)) ∧
      (garden f).own.length=(garden f).opposite.length ∧ ∃ t∈(garden f).own,∀v∈(garden f).opposite,v<t := by
  have vmem : ∀ a∈cards f,Valid f a := fun a => (valid_iff f a).1
  have converted : RW f (cards f) (cards f) (initial f) ↔ Cert.W (hand f true) (hand f false) (initial f) := by
    apply wins_map (card f true) (card f false) _ _ _ _ (Valid f) _ _ _ vmem vmem
    exact fun a b _ _ => ⟨Iff.rfl,fun x => (Eval.update_correct _ _ x).symm⟩
  have regular : Cert.Regular (hand f true) (hand f false) := by
    constructor
    · simp [hand,card,List.map_map,Function.comp_def]
    · apply List.all_eq_true.2; intro a ha
      obtain ⟨a,va,rfl⟩ := List.mem_map.1 ha
      apply List.all_eq_true.2; intro b hb
      obtain ⟨b,_,rfl⟩ := List.mem_map.1 hb
      by_cases e : group a=group b
      · simp [card,e,Nat.le_of_lt (bound_strict f (vmem a va) e)]
      · simp [card,e]
  have ok (side : Bool) : Cert.payloadOK (labelWidth f) (depth f) (hand f side)=true := by
    apply List.all_eq_true.2; intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ht
    apply decide_eq_true
    refine ⟨?_,bound_fit _ _ _⟩
    have lim : 3*(count f+f.cs.length+1)<2^(labelWidth f) := Nat.lt_log2_self
    have v := vmem a ha
    cases a <;> simp only [Valid,card,group] at * <;> unfold count at * <;> omega
  have somecard : hand f false≠[] := by
    have hh : (.gate 0 : Card) ∈ cards f := (valid_iff _ _).2 (count_pos f)
    have hm : card f false (.gate 0)∈(cards f).map (card f false) := List.mem_map.2 ⟨_,hh,rfl⟩
    intro eq; change (cards f).map (card f false)=[] at eq
    rw [eq] at hm; cases hm
  have sim := Cert.promised_geometry regular somecard (ok true) (ok false)
    (Nat.lt_trans Nat.zero_lt_one (score_pos f 0 _)) (score_fit f 0 (start_fit f 0) (by decide : 2<4))
  exact ⟨converted.trans sim.1,sim.2⟩

theorem compiled_outcomes (f : Input) :
    (RW f (cards f) (cards f) (initial f) ↔ NormalGarden.Win (garden f)) ∧
      NormalGarden.Win (GardenQBF.flip (garden f)) := by
  have h := compiled_promise f
  exact ⟨h.1,h.2.1⟩

theorem split_round {d s a b p q y : Nat} (hp : p<2^d) (hq : q<2^d) (hy : y<2^d)
    (ua : upper a s=s ^^^ a) (db : lower b (s ^^^ a)=(s ^^^ a) ^^^ b) :
    round (block d a p) (block d b q) (block d s y) =
      block d ((s ^^^ a) ^^^ b) (round p q y) := by
  unfold round
  rw [upper_split hy hp ua,lower_split (upper_fits d p y hp hy) hq db]

theorem guard_round {d s g p q y : Nat} (hp : p<2^d) (hq : q<2^d) (hy : y<2^d)
    (dis : s &&& g=0) :
    round (block d g p) (block d g q) (block d s y)=block d s (round p q y) := by
  have sub : (s ^^^ g) &&& g=g := by
    apply Nat.eq_of_testBit_eq; intro i
    have hh := congrArg (fun k : Nat => k.testBit i) dis
    simp only [Nat.testBit_and,Nat.zero_testBit] at hh
    cases es : s.testBit i <;> cases eg : g.testBit i <;> simp_all
  simpa [Nat.xor_assoc] using split_round hp hq hy (upper_disjoint dis) (lower_subset sub)

theorem gate_round {w d s t p q y : Nat} (hs : s<2^w) (ht : t<2^w)
    (hp : p<2^d) (hq : q<2^d) (hy : y<2^d) :
    round (block d (top w-s) p) (block d (top w-t) q) (block d s y)=block d t (round p q y) := by
  have full (x : Nat) (hx : x<2^w) : x ^^^ (top w-x)=top w := by
    unfold top; rw [← VariableGates.full_xor w x hx, Nat.xor_comm (2^w-1) x,←Nat.xor_assoc]; simp [top]
  have st := full s hs
  have back : top w ^^^ (top w-t)=t := by unfold top; rw [← VariableGates.full_xor w t ht]; simp [top,←Nat.xor_assoc]
  have hu : upper (top w-s) s=top w := VariableGates.full_upper _ _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (top_lt _)) hs (Nat.le_refl _)
  have hd := lower_full (w:=w) (q:=top w-t) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (top_lt _))
  have bnd : t≤top w := by unfold top; omega
  have hd' : lower (top w-t) (s ^^^ (top w-s)) = (s ^^^ (top w-s)) ^^^ (top w-t) := by rw [st,hd,back]; omega
  simpa [st,back] using split_round hp hq hy (hu.trans st.symm) hd'

theorem gate_step (f : Input) {k y : Nat} (h : k≠count f-1) (hy : y<2^(lowWidth f)) :
    update f (.gate k) (.gate k) (block (lowWidth f) (stage f k) y)=
      block (lowWidth f) (stage f (k+1)) (round (gateLow f k true) (gateLow f k false) y) := by
  simpa [update,bound,h] using gate_round (stage_fit f k) (stage_fit f (k+1))
    (gateLow_fit f k true) (gateLow_fit f k false) hy

theorem within_gate (f : Input) {k s r : Nat} (h : k%3≠2) (hs : s<2^(dataWidth f)) (hr : r<4) :
    update f (.gate k) (.gate k) (score f k s r)=score f (k+1) s r := by
  have hp := pos_n f
  have ne : k≠count f-1 := by unfold count; omega
  rw [score,gate_step f ne (low_fit f hs hr)]
  simp [score,gateLow,h,round,upper,lower]

theorem connect_gate (f : Input) (i r : Nat) (next : i+1<n f) (hr : r<4) :
    update f (.gate (3*i+2)) (.gate (3*i+2)) (score f (3*i+2) (endData f i) r) =
    score f (3*(i+1)) (startData f (i+1)) r := by
  rw [score,gate_step f (by unfold count; omega) (low_fit f (end_fit f i) hr)]
  have h (a : Nat) (small : a<2^(dataWidth f)) : a≤top (dataWidth f) := by unfold top; omega
  have t := Variable.transfer (h _ (end_fit f i)) (h _ (start_fit f (i+1))) hr
  simpa [score,gateLow,Nat.mul_add_div,Nat.mul_add_mod,Nat.mul_add,Nat.add_assoc] using congrArg (block (lowWidth f) (stage f (3*i+2+1))) t

theorem final_gate (f : Input) (i : Nat) (last : i+1=n f) (y : Nat) (fit : y<2^(depth f)) :
    0<update f (.gate (3*i+2)) (.gate (3*i+2)) y ↔ threshold f≤y := by
  have eq : 3*i+2 = count f-1 := by unfold count; omega
  simp only [update,bound,eq,if_true,Bool.false_eq_true,if_false]
  have th := score_fit f (count f-1) (end_fit f (n f-1)) (by decide : 2<4)
  rw [terminal_gate (full_size f) (by unfold threshold top; omega) (by unfold top; omega)]
  split <;> omega

end UnaryGarden.Compiler
