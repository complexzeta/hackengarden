import UnaryEquivalence

namespace UnaryGarden.Compiler
open GardenQBF XorBounds SuitedGame
/-- Lower bound on the explicit input length, counting flags and clause delimiters. -/
def scale (f : Input) := 1+n f+f.cs.length

def heightPoly : BoundPoly :=
  let s := BoundPoly.input
  let m := 2*s*(1+s)
  let row := 2*(m+1)
  let r2 := row*row
  let r4 := r2*r2
  let r8 := r4*r4
  let data := 16*(r8*r8)
  let idBase := 2*(s+1)
  let clock := 8*(2*(3*s+1))*(idBase*idBase)
  let label := 2*(3*(4*s+1)+1)
  8*(clock*data)*label*label

def sizePoly : BoundPoly :=
  let s := BoundPoly.input
  1+(2*(5*s+s+1))*(heightPoly+3)

theorem pow_width (x : Nat) : 2^(x.log2+1)≤2*(x+1) := by
  by_cases e : x=0
  · simp [e]
  · have h := Nat.log2_self_le e; rw [Nat.pow_succ]; omega

theorem payload_base (f : Input) :
    2^(depth f) ≤ (8*(2*(3*scale f+1))*(2*(scale f+1))^2)*
      (16*(2*(2*scale f*(1+scale f)+1))^16) := by
  let s := scale f
  have nv : n f≤s := by dsimp [s,scale]; omega
  have nc : f.cs.length≤s := by dsimp [s,scale]; omega
  have l : (rows f).length=16*((n f*(2*(f.cs.length+1))).log2+1) := by
    have h := (Cover.row_lengths (n f) (16*((Words.requests (n f) (matrix f)).length.log2+1))
      (Words.requests (n f) (matrix f))).1
    simpa [rows,Cover.family,Words.request_count,matrix] using h
  have m : n f*(2*(f.cs.length+1))≤2*s*(1+s) := by
    have h := Nat.mul_le_mul nv (Nat.mul_le_mul_left 2 (Nat.add_le_add_right nc 1))
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm] using h
  have a := pow_width (n f*(2*(f.cs.length+1)))
  have data : 2^(lowWidth f)≤16*(2*(2*s*(1+s)+1))^16 := by
    unfold lowWidth dataWidth; rw [l,Nat.mul_comm 16,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    have h := Nat.pow_le_pow_left (show 2^((n f*(2*(f.cs.length+1))).log2+1)≤2*(2*s*(1+s)+1) by omega) 16
    omega
  have idb : 2^(idWidth f) ≤ 2*(s+1) := by have := pow_width (n f); unfold idWidth; omega
  have rb : 2^((count f).log2+1) ≤ 2*(3*s+1) := by have := pow_width (count f); unfold count at *; omega
  have ck : 2^(clockWidth f)≤8*(2*(3*s+1))*(2*(s+1))^2 := by
    unfold clockWidth
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (idWidth f),Nat.pow_mul]
    have h := Nat.mul_le_mul rb (Nat.pow_le_pow_left idb 2)
    rw [Nat.mul_assoc 8]
    omega
  rw [depth,Nat.pow_add]
  exact Nat.mul_le_mul ck data

theorem group_fit (f : Input) (a : Card) (v : Valid f a) : group a<2^(labelWidth f) := by
  have lim : 3*(count f+f.cs.length+1)<2^(labelWidth f) := Nat.lt_log2_self
  cases a <;> simp only [Valid,group] at * <;> unfold count at * <;> omega

theorem unary_height (f : Input) {v : Nat}
    (h : v∈(garden f).opposite ∨ v∈(garden f).own) : v+1≤heightPoly.eval (scale f) := by
  have fits (side : Bool) : Tags.Fits (labelWidth f) ((hand f side).map (Cert.pack (depth f))) := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.1 ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hc
    exact group_fit _ _ ((valid_iff _ _).1 ht)
  have p := Physical.height_bound (fits true) (fits false) (score_fit f 0 (start_fit f 0) (by decide : 2<4)) h
  have l : 2^(labelWidth f)≤2*(3*(4*scale f+1)+1) := by
    have := pow_width (3*(count f+f.cs.length+1)); unfold labelWidth count scale at *; omega
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (payload_base f)) l) l
  apply Nat.le_trans p (Nat.le_trans (Nat.mul_le_mul_left 2 b) (Nat.le_of_eq ?_))
  let x := 2*(2*scale f*(1+scale f)+1)
  have sq (x : Nat) : x^16=((x*x)*(x*x)*((x*x)*(x*x)))*((x*x)*(x*x)*((x*x)*(x*x))) := by
    rw [show 16=8+8 by decide,Nat.pow_add,show 8=4+4 by decide,Nat.pow_add,
      show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]
  change 2*(4*((8*(2*(3*scale f+1))*(2*(scale f+1))^2)*(16*x^16))*_ * _)=_
  rw [sq,Nat.pow_two]
  simp only [heightPoly,BoundPoly.eval,x,Nat.mul_assoc,Nat.reduceMul]
  omega

theorem deck_length (f : Input) (i k : Nat) : (deck f i k).length≤5*k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have tail := ih (i+1); cases h : allQ f i <;> simp [deck,variables,h] <;> omega

theorem unary_size (f : Input) : Space.unarySize (garden f)≤sizePoly.eval (scale f) := by
  let g := garden f
  let s := scale f
  let H := heightPoly.eval s
  have length (side : Bool) : (hand f side).length≤5*s+s := by
    have := deck_length f 0 (n f); simp [hand,cards]; dsimp [s,scale]; omega
  have ls : g.own.length+g.opposite.length≤2*(5*s+s+1) := by
    have a := length true; have b := length false
    simpa [g,garden,Cert.draw,Physical.garden,BareWrapper.liftHand,Physical.redBase,Physical.blueBase]
      using (show (hand f false).length+1+((hand f true).length+1)≤_ by omega)
  have us (xs : List Nat) (hv : ∀ a∈xs,a≤H) : xs.sum≤xs.length*H := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha := hv _ (.head _); have hb := ih (fun z hz => hv z (.tail _ hz))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have b₁ := us g.own (fun a h => Nat.le_of_succ_le (unary_height f (Or.inr h)))
  have b₂ := us g.opposite (fun a h => Nat.le_of_succ_le (unary_height f (Or.inl h)))
  have both := Nat.add_le_add b₁ b₂
  rw [←Nat.add_mul] at both
  have sz := Nat.mul_le_mul_right (H+3) ls
  rw [Nat.mul_add] at sz
  have emp : g.heaps=[] := rfl
  change Space.unarySize g≤1+(2*(5*s+s+1))*(H+3)
  simp only [Space.unarySize,Space.edges,Space.components,emp,List.sum_nil,List.length_nil]
  omega

end UnaryGarden.Compiler
