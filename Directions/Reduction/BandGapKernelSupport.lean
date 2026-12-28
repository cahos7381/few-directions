module

public import Directions.Reduction.BandGapKernelIsotropic

/-!
# Normalization and bounded support survive passage to the limit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

theorem norm_of_diameter {P : Finset ℂ} {B : ℝ} (hn : Isotropic P)
    (hdiam : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B) (p : ℂ) (hp : p ∈ P) : ‖p‖ ≤ B := by
  have hn' : (0 : ℝ) < P.card := by
    exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨p, hp⟩)
  have h : ‖∑ z ∈ P, (p-z)‖ ≤ ∑ _ ∈ P, B :=
    (norm_sum_le _ _).trans (sum_le_sum fun z hz => hdiam p hp z hz)
  rw [sum_sub_distrib, sum_first_zero hn, sub_zero, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h hn'

variable {P : ℕ → Finset ℂ} {μ : Measure ℂ}

theorem isotropic_limit (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i)) :
    (∫ z, z ∂μ) = 0 ∧ (∫ z, z ^ 2 ∂μ) = 0 := by
  constructor
  · refine tendsto_nhds_unique (hl _ continuous_id) (Tendsto.congr'
      (Eventually.of_forall fun i => ?_) tendsto_const_nhds)
    change 0 = (∑ p ∈ P i, p) / (P i).card
    rw [sum_first_zero (hn i), zero_div]
  refine tendsto_nhds_unique (hl _ (continuous_id.pow 2)) (Tendsto.congr'
    (Eventually.of_forall fun i => ?_) tendsto_const_nhds)
  change 0 = (∑ p ∈ P i, p^2) / (P i).card
  rw [sum_second_zero (hn i), zero_div]

theorem support_diameter [IsProbabilityMeasure μ] {B : ℝ} {p : ℂ}
    (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r)) : ‖p‖ ≤ B := by
  by_contra! h
  let r := min 1 (‖p‖ - B)
  have hr : 0 < r := lt_min zero_lt_one (sub_pos.mpr h)
  have hpos := cone_integral (hs r hr) (min_le_left _ _)
  have hc := hl (fun z => (cone p r z : ℂ)) (continuous_ofReal.comp (cone_cont p r))
  have he : (∫ z, (cone p r z : ℂ) ∂μ) = ((∫ z, cone p r z ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := cone p r)
  have hzero (i : ℕ) : empirical (P i) (fun z => (cone p r z : ℂ)) = 0 := by
    rw [empirical, sum_eq_zero, zero_div]
    intro z hz
    have hz' := norm_of_diameter (hn i) (hdiam i) z hz
    have he' : cone p r z = 0 := by
      by_contra hnz
      have he'' := (cone_pos.mp hnz).trans_le (min_le_right _ _)
      linarith [norm_sub_norm_le p z]
    rw [he', ofReal_zero]
  have hi := tendsto_nhds_unique hc (Tendsto.congr'
    (Eventually.of_forall fun i => (hzero i).symm) tendsto_const_nhds)
  rw [he, ofReal_eq_zero] at hi
  exact hpos.ne' hi

end BandGap

end Directions
