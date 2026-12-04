import UnaryRounds

/-! Bitwise evaluation of the XOR extrema. The fuel is the bound's bit width.
This gives small kernel computations even for a tall explicitly specified garden. -/
namespace UnaryGarden.Eval
open XorBounds

private theorem loose_bound {r a v p d : Nat} (hr : r<a) (hv : v<2^d) :
    block d r v ≤ block d a p := by
  have h := Nat.mul_le_mul_left (2^d) (show r+1 ≤ a by omega)
  simp only [Nat.mul_add,Nat.mul_one] at h
  unfold block; omega

theorem upper_loose {s a x p d : Nat} (hx : x<2^d) (hp : p<2^d)
    (loose : upper a s ≠ s ^^^ a) :
    upper (block d a p) (block d s x) = block d (upper a s) (top d) := by
  obtain ⟨r,hr,er⟩ := upper_attained a s
  have hlt : r<a := by apply Nat.lt_of_le_of_ne hr; intro he; exact loose (he ▸ er)
  have ht : top d < 2^d := by unfold top; have := Nat.two_pow_pos d; omega
  have h := le_upper (block d s x) (block d a p) (block d r (x ^^^ top d))
    (loose_bound hlt (Nat.xor_lt_two_pow hx ht))
  rw [xor_block _ _ _ _ _ hx (Nat.xor_lt_two_pow hx ht), ← Nat.xor_assoc,
    Nat.xor_self,Nat.zero_xor,←er] at h
  apply Nat.le_antisymm _ h
  generalize he : upper (block d a p) (block d s x) = z
  have hi := upper_project (block d a p) (block d s x) d
  rw [he,block_div _ _ _ hx,block_div _ _ _ hp] at hi
  have full := split_block d z
  rw [hi] at full
  have hm := Nat.mod_lt z (Nat.two_pow_pos d)
  unfold block top at *
  omega

theorem lower_loose {s a x p d : Nat} (hx : x<2^d) (hp : p<2^d)
    (loose : lower a s ≠ s ^^^ a) :
    lower (block d a p) (block d s x) = block d (lower a s) 0 := by
  obtain ⟨r,hr,er⟩ := lower_attained a s
  have hlt : r<a := by apply Nat.lt_of_le_of_ne hr; intro he; exact loose (he ▸ er)
  have h := lower_le (block d s x) (block d a p) (block d r x) (loose_bound hlt hx)
  rw [xor_block _ _ _ _ _ hx hx, Nat.xor_self, ←er] at h
  apply Nat.le_antisymm h
  generalize he : lower (block d a p) (block d s x) = z
  have hi := lower_project (block d a p) (block d s x) d
  rw [he,block_div _ _ _ hx,block_div _ _ _ hp] at hi
  have full := split_block d z
  rw [hi] at full
  unfold block at *
  omega

def fast (maximize : Bool) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, p, x =>
    let hi := fast maximize k (p/2) (x/2)
    let bit := if p%2=0 ∧ hi=(x/2 ^^^ p/2) then x%2 else if maximize then 1 else 0
    2*hi+bit

private theorem smallU (p x : Nat) (hp : p<2) (hx : x<2) :
    upper p x = if p=0 then x else 1 := by
  have a : p=0 ∨ p=1 := by omega
  have b : x=0 ∨ x=1 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> decide

private theorem smallD (p x : Nat) (hp : p<2) (hx : x<2) :
    lower p x = if p=0 then x else 0 := by
  have a : p=0 ∨ p=1 := by omega
  have b : x=0 ∨ x=1 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> decide

theorem fast_correct (k p x : Nat) (hp : p<2^k) :
    fast true k p x=upper p x ∧ fast false k p x=lower p x := by
  induction k generalizing x p with
  | zero =>
    have he : p=0 := by simpa using hp
    subst p; exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    have hhalf := ih (p/2) (x/2) (by omega)
    have hx : x%2 < 2^1 := by omega
    have hq : p%2 < 2^1 := by omega
    have lp : block 1 (p/2) (p%2) = p := split_block 1 p
    have lx : block 1 (x/2) (x%2) = x := split_block 1 x
    constructor
    · simp only [fast,hhalf.1]
      by_cases eq : upper (p/2) (x/2) = (x/2 ^^^ p/2)
      · have hh := upper_split hx hq eq
        rw [lp,lx,smallU _ _ hq hx] at hh
        simp [hh,eq,block]
      · have hh := upper_loose hx hq eq
        rw [lp,lx] at hh
        simp [hh,eq,block,top]
    · simp only [fast,hhalf.2]
      by_cases eq : lower (p/2) (x/2) = (x/2 ^^^ p/2)
      · have hh := lower_split hx hq eq
        rw [lp,lx,smallD _ _ hq hx] at hh
        simp [hh,eq,block]
      · have hh := lower_loose hx hq eq
        rw [lp,lx] at hh
        simp [hh,eq,block]

/-- A fixed 16-bit path lets the kernel reduce concrete examples directly.
The logarithmic fallback handles all larger bounds. -/
def width (p : Nat) := if p<2^16 then 16 else p.log2+1

theorem fits_width (p : Nat) : p<2^(width p) := by
  unfold width; split
  next h => exact h
  next _ => exact Nat.lt_log2_self

def update (p q x : Nat) := fast false (width q) q (fast true (width p) p x)

theorem update_correct (p q x : Nat) : update p q x=round p q x := by
  unfold update round
  rw [(fast_correct _ _ _ (fits_width _)).1,(fast_correct _ _ _ (fits_width _)).2]

/-- Inverting a round gives the least input from which it can reach the
required continuation threshold. -/
theorem adjoint (p x t : Nat) : t ≤ upper p x ↔ lower p t ≤ x := by
  constructor
  · intro h; exact Nat.le_trans (lower_mono p _ _ h) (matching_reply p p x (Nat.le_refl _))
  · intro h; exact Nat.le_trans (echo p p t (Nat.le_refl _)) (upper_mono p _ _ h)

def need (p q t : Nat) := if t=0 then 0 else lower p (upper q (t-1)+1)

theorem need_correct (p q t x : Nat) : t≤round p q x ↔ need p q t ≤ x := by
  by_cases ht : t=0
  · simp [ht,need]
  · have h := adjoint q (t-1) (upper p x)
    have hh := adjoint p x (upper q (t-1)+1)
    unfold round need
    rw [if_neg ht]
    omega

end UnaryGarden.Eval
