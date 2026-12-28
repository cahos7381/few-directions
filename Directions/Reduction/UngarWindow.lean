module

public import Directions.Reduction.UngarSeam

/-!
# Distinct slots in a cyclic window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def window (m i k : ℕ) := (Ico (i+m+1-k) (i+m+1+k)).image (fun s => s%m)

theorem distinct (hl : l < r) (hr : r < l+m) : l%m ≠ r%m := by
  intro he
  have hz : l+0 ≡ l+(r-l) [MOD m] := by
    rw [add_zero,Nat.add_sub_of_le hl.le]
    exact he
  have h : 0%m = (r-l)%m := Nat.ModEq.add_left_cancel (Nat.ModEq.refl l) hz
  rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem window_size (i : ℕ) (hk : 2*k ≤ m) : (window m i k).card = 2*k := by
  unfold window
  rw [card_image_of_injOn,Nat.card_Ico]
  · omega
  intro a ha b hb he
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hb
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (distinct h (by omega : b < a+m) he)
  · exact h
  exact False.elim (distinct h (by omega : a < b+m) he.symm)

theorem right_ne (hi : i < m) (h : i+m < s) (h' : s < i+m+m) : i ≠ s%m := by
  have hne := distinct h h'
  rwa [Nat.add_mod_right,Nat.mod_eq_of_lt hi] at hne

theorem left_ne (hi : i < m) (h : s < i+m) (h' : i+m < s+m) : i ≠ s%m := by
  have hne := (distinct h h').symm
  rwa [Nat.add_mod_right,Nat.mod_eq_of_lt hi] at hne

end Ungar

end Directions
