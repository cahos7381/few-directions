/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapPlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Tower

/-! A sequence of planar tests for each multiplier. The leading
coefficient of the normalized boundary is one. -/

open Words

theorem witness_budget {q : ℝ} {n : ℕ} (hq : 1<q) (hn : 2≤n) :
    ∃ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card=k+3 ∧
      n^3 ≤ k ∧ k ≤ n*(digits (n^3) q n).card ∧
      n^2 * ((lines P).card-k-1) ≤ (n+2)*k := by
  have hp : 0<n := by omega
  have hm : 2≤n^3 := by exact le_trans hn (Nat.le_self_pow (by decide) _)
  have hq' : q≠0 := by linarith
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
  have h₀ : (0:ℝ)∈A := hs (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  have h₁ : (1:ℝ)∈A := hs (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)
  have hl := card_le_card hs
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hl
  refine ⟨plane q A,A.card,noncollinear q h₀ h₁,?_,?_,no_pattern hq _,
    section_card hq _,plane_card hq _,hl,layers_card q _ n,?_⟩
  · simpa using horizontal q h₀
  · simpa using horizontal q h₁
  have hu : n^2 * (A.image (· + 1) \ A).card ≤ A.card := by
    have ht := translate_budget (n^2) hq' hp
    rw [←pow_succ'] at ht
    exact ht
  have hv : n * (A.image (q * ·) \ A).card ≤ A.card := dilate_card hq' Y n
  have hh : n^2 ≤ A.card := (Nat.pow_le_pow_right hp (by decide : 2≤3)).trans hl
  apply (Nat.mul_le_mul_left _ (angle_budget q h₀ h₁)).trans
  generalize (A.image (· + 1) \ A).card = u at hu ⊢
  generalize (A.image (q * ·) \ A).card = v at hv ⊢
  nlinarith [Nat.mul_le_mul_left n hv]

end Tower

end Boundary

end Directions.Critical
