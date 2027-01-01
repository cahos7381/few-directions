/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexTower.CGTowerDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Complex affine witnesses with leading coefficient one. -/

namespace ComplexGap

open Tower

theorem tower_witness_nonzero {q : ℂ} {n : ℕ} (hq : q ≠ 0) (hn : 2 ≤ n) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n^3 ≤ A.card ∧ A.card ≤ n*(digits (n^3) q n).card ∧
      n^2*(1+(A.image (· + 1) \ A).card + (A.image (q * ·) \ A).card) ≤ (n+2)*A.card := by
  have hp : 0<n := by omega
  have hm : 2≤n^3 := le_trans hn (Nat.le_self_pow (by decide) _)
  let Y := digits (n^3) q n
  let A := layers q Y n
  have hs : (range (n^3)).image Nat.cast ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply seed_subset q _ hp
    unfold Y
    cases n with
    | zero => omega
    | succ n => exact digit_mem.mpr ⟨i,mem_range.mp hi,0,digit_zero hm q n,by simp⟩
  have h₀ : (0:ℂ)∈A := hs (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  have h₁ : (1:ℂ)∈A := hs (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)
  have hl := card_le_card hs
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hl
  refine ⟨A,h₀,h₁,hl,layers_card q _ n,?_⟩
  have hu : n^2 * (A.image (· + 1) \ A).card ≤ A.card := by
    have ht := translate_budget (n^2) hq hp
    rw [←pow_succ'] at ht
    exact ht
  have hv : n * (A.image (q * ·) \ A).card ≤ A.card := dilate_card hq Y n
  have hh : n^2 ≤ A.card := (Nat.pow_le_pow_right hp (by decide : 2≤3)).trans hl
  generalize (A.image (· + 1) \ A).card = u at hu ⊢
  generalize (A.image (q * ·) \ A).card = v at hv ⊢
  nlinarith [Nat.mul_le_mul_left n hv]

theorem tower_witness {q : ℂ} {n : ℕ} (hq : 1 < ‖q‖) (hn : 2 ≤ n) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n^3 ≤ A.card ∧ A.card ≤ n*(digits (n^3) q n).card ∧
      n^2*(1+(A.image (· + 1) \ A).card + (A.image (q * ·) \ A).card) ≤ (n+2)*A.card := by
  apply tower_witness_nonzero _ hn
  exact fun h => by norm_num [h] at hq

end ComplexGap

end Directions.Critical
