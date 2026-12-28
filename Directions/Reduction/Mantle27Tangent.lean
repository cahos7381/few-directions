module

public import Directions.Reduction.Mantle27Variation

/-!
# Quadratic maximization under a mass constraint
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lo hi u : Ω → ℝ} {F : (Ω → ℝ) → ℝ}

/-- A competitor obtained from a measurable density between zero and the cap
by transferring mass. The variable `d` is the increment, not the new density. -/
def Transfer (μ : Measure Ω) (lo hi d : Ω → ℝ) : Prop :=
  Measurable d ∧ Integrable d μ ∧
    (∀ᵐ x ∂μ, -lo x ≤ d x ∧ d x ≤ hi x) ∧ (∫ x, d x ∂μ) = 0

theorem Transfer.scale {d : Ω → ℝ} (hd : Transfer μ lo hi d)
    (hlo : 0 ≤ᵐ[μ] lo) (hhi : 0 ≤ᵐ[μ] hi) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Transfer μ lo hi (fun x => t * d x) := by
  refine ⟨hd.1.const_mul t,hd.2.1.const_mul t,?_,?_⟩
  · filter_upwards [hd.2.2.1,hlo,hhi] with x hx hl hh
    have h₁ := mul_le_mul_of_nonneg_left hx.1 ht.1
    have h₂ := mul_le_mul_of_nonneg_left hx.2 ht.1
    rw [mul_neg] at h₁
    exact ⟨(neg_le_neg (mul_le_of_le_one_left hl ht.2)).trans h₁,
      h₂.trans (mul_le_of_le_one_left hh ht.2)⟩
  rw [integral_const_mul,hd.2.2.2,mul_zero]

/-- A maximum along each feasible segment forces the linear coefficient to be
nonpositive. This does not need a sign assumption on the quadratic term. -/
theorem quadratic_slope {p q r : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, r + t * p + t^2 * q ≤ r) : p ≤ 0 := by
  apply le_of_not_gt
  intro hp
  have hden := add_pos_of_nonneg_of_pos (abs_nonneg q) one_pos
  let t := min 1 (p / (|q| + 1))
  have ht : 0 < t := lt_min one_pos (div_pos hp hden)
  have hb := (le_div_iff₀ hden).mp (show t ≤ p / (|q|+1) from min_le_right ..)
  have hq := mul_le_mul_of_nonneg_left (neg_abs_le q) ht.le
  have h₀ : 0 < p + t * q := by linarith only [ht,hb,hq]
  have h₁ := mul_pos ht h₀
  have h₂ := h t ⟨ht.le,min_le_left ..⟩
  linarith only [h₁,h₂]

theorem stationary_of_maximum
    (hlo : 0 ≤ᵐ[μ] lo) (hhi : 0 ≤ᵐ[μ] hi)
    (hmax : ∀ d : Ω → ℝ, Transfer μ lo hi d → F (fun x => lo x + d x) ≤ F lo)
    (hexp : ∀ d : Ω → ℝ, Transfer μ lo hi d → ∃ q : ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      F (fun x => lo x + t * d x) = F lo + t * (∫ x, u x * d x ∂μ) + t^2 * q) :
    Stationary μ lo hi u := by
  intro d hd hi' hb h0
  have h : Transfer μ lo hi d := ⟨hd,hi',hb,h0⟩
  obtain ⟨q,hq⟩ := hexp d h
  apply quadratic_slope (q := q) (r := F lo)
  intro t ht
  rw [← hq t ht]
  exact hmax _ (h.scale hlo hhi ht)

end Directions.Mantle
