module

public import Directions.Reduction.SlabDistance

/-!
# A sharp diameter bound for the distance energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}

theorem diameter_pair (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ z ∧ z ≤ b) :
    (b - a) * |x - z| ≤ ((b - a) ^ 2 - (2 * x - (a + b)) * (2 * z - (a + b))) / 2 := by
  rcases le_total x z with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.2)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hx.2)]

def shifted (a b x : ℝ) : ℝ := 2 * x - (a + b)

theorem shifted_integrable [IsFiniteMeasure μ] (hμ : Bounded μ) (a b : ℝ) :
    Integrable (shifted a b) μ :=
  ((moment_integrable hμ).const_mul 2).sub (integrable_const _)

theorem diameter_row [IsFiniteMeasure μ] (hμ : Bounded μ) (hs : Within μ a b)
    (hx : a ≤ x ∧ x ≤ b) :
    2 * (b - a) * value μ x ≤ mass μ * (b - a) ^ 2 -
    shifted a b x * ∫ y, shifted a b y ∂μ := by
  have hi := (integrable_const ((b - a) ^ 2 : ℝ) (μ := μ)).sub
    ((shifted_integrable hμ a b).const_mul (shifted a b x))
  have hh := integral_mono_ae ((dist_integrable hμ x).const_mul (2 * (b - a))) hi
    (hs.mono fun y hy => by
      change 2 * (b - a) * |x - y| ≤ (b - a) ^ 2 - shifted a b x * shifted a b y
      unfold shifted
      linarith only [diameter_pair hx hy])
  simp only [Pi.sub_apply, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrable_const _)
      ((shifted_integrable hμ a b).const_mul (shifted a b x)), integral_const, smul_eq_mul] at hh
  exact hh

theorem diameter_energy [IsFiniteMeasure μ] (hμ : Bounded μ) (hs : Within μ a b)
    (hab : a < b) : energy μ μ ≤ (b - a) * mass μ ^ 2 / 2 := by
  let M := ∫ y, shifted a b y ∂μ
  have hh : ∀ᵐ x ∂μ, 2 * (b - a) * value μ x ≤
      mass μ * (b - a) ^ 2 - shifted a b x * M :=
    hs.mono fun _ hx => diameter_row hμ hs hx
  have hi := integral_mono_ae ((value_integrable hμ hμ).const_mul (2 * (b - a)))
    ((integrable_const _).sub ((shifted_integrable hμ a b).mul_const M)) hh
  simp only [Pi.sub_apply, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrable_const _) ((shifted_integrable hμ a b).mul_const M),
    MeasureTheory.integral_mul_const, integral_const, smul_eq_mul] at hi
  change 2 * (b - a) * energy μ μ ≤ mass μ * (mass μ * (b - a) ^ 2) - M * M at hi
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
  linarith only [hi, sq_nonneg M]

theorem same_side [IsFiniteMeasure μ] (hμ : Bounded μ) (hs : Within μ a b)
    (hab : a ≤ b) : energy μ μ ≤ (b - a) * mass μ ^ 2 / 2 := by
  rcases hab.eq_or_lt with rfl|h
  · have hj : ∀ᵐ x ∂μ, value μ x = 0 := by
      filter_upwards [hs] with x hx
      have he : (fun y => |x - y|) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [hs] with y hy
        rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1, sub_self, abs_zero]
      unfold value
      rw [integral_congr_ae he, MeasureTheory.integral_zero]
    unfold energy
    rw [integral_congr_ae hj]
    simp
  · exact diameter_energy hμ hs h

end Slab

end Directions
