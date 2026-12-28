module

public import Directions.Reduction.BandGapTangentDistance

/-!
# Equicontinuity of the two families of integrals
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

def empiricalReal (P : Finset ℂ) (f : ℂ → ℝ) := (∑ x ∈ P, f x) / P.card

def tubeRow (P : Finset ℂ) (K : Set (ℂ × ℂ)) (δ : ℝ) (x : ℂ) :=
  empiricalReal P (fun z => tube K δ (x,z))

def tubeIntegral (μ : Measure ℂ) (K : Set (ℂ × ℂ)) (δ : ℝ) (x : ℂ) :=
  ∫ z, tube K δ (x,z) ∂μ

theorem real_diff {P : Finset ℂ} (hp : P.Nonempty) {f g : ℂ → ℝ} {D : ℝ}
    (h : ∀ x ∈ P, |f x - g x| ≤ D) :
    |empiricalReal P f - empiricalReal P g| ≤ D := by
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  rw [empiricalReal, empiricalReal, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_pos hn, div_le_iff₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

theorem row_diff {P : Finset ℂ} (hp : P.Nonempty) (K : Set (ℂ × ℂ)) (δ : ℝ) (x y : ℂ) :
    |tubeRow P K δ x - tubeRow P K δ y| ≤ dist x y :=
  real_diff hp (fun z _ => tube_lip_left K δ x y z)

theorem row_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (K : Set (ℂ × ℂ)) (hd : 0 < δ) (x : ℂ) :
    Integrable (fun z => tube K δ (x,z)) μ :=
  Integrable.of_bound ((tube_lip K δ).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable δ
    (Eventually.of_forall fun z => tube_bound K hd (x,z))

theorem integral_cont (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (K : Set (ℂ × ℂ)) (hd : 0 < δ) : Continuous (tubeIntegral μ K δ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← Real.norm_eq_abs, tubeIntegral, tubeIntegral,
    ← integral_sub (row_integrable μ K hd x) (row_integrable μ K hd y)]
  have h : ∀ᵐ z ∂μ, ‖tube K δ (x,z) - tube K δ (y,z)‖ ≤ dist x y :=
    Eventually.of_forall fun z => by simpa using tube_lip_left K δ x y z
  simpa using norm_integral_le_of_norm_le_const h

omit [IsProbabilityMeasure μ] in
theorem row_limit (hl : EmpiricalLimit P μ) (K : Set (ℂ × ℂ)) (δ : ℝ) (x : ℂ) :
    Tendsto (fun i => tubeRow (P i) K δ x) atTop (𝓝 (tubeIntegral μ K δ x)) :=
  real_empirical_limit hl _ ((tube_lip K δ).continuous.comp
    (continuous_const.prodMk continuous_id))

end BandGap

end Directions
