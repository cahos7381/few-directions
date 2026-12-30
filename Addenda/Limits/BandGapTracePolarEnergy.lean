module

public import Addenda.Limits.BandGapTracePolarBound

/-!
# It suffices to control the negative logarithm at centres belonging to the image
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem nonpolar_of_supported (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hm : 0 < μ Set.univ) (hc : IsCompact S) (hs : ∀ᵐ w ∂μ, w ∈ S)
    {B : ℝ≥0∞} (hb : B ≠ ⊤) (hl : ∀ c ∈ S, negativeLogMass μ c ≤ B) :
    ¬ logPolar S := by
  let a := (μ Set.univ)⁻¹
  have ha : a ≠ ⊤ := ENNReal.inv_ne_top.mpr hm.ne'
  have hν : IsProbabilityMeasure (a • μ) := by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm.ne' (measure_ne_top _ _)
  have hv : ∀ᵐ w ∂(a • μ), w ∈ S := by
    rw [ae_iff,smul_apply,ae_iff.mp hs,smul_zero]
  have hw : ∀ᵐ c ∂(a • μ), negativeLogMass (a • μ) c ≤ a * B := by
    filter_upwards [hv] with c ht
    rw [negativeLogMass,lintegral_smul_measure,smul_eq_mul]
    exact mul_le_mul_right (hl c ht) a
  intro hp
  have hh := lintegral_mono_ae (μ := a • μ) (g := fun _ => a * B) hw
  rw [hp S (Set.Subset.refl _) hc _ hν hv,lintegral_const,measure_univ,mul_one] at hh
  exact (ENNReal.mul_ne_top ha hb) (top_le_iff.mp hh)

theorem polar_target_nonpolar [IsFiniteMeasure μ] (hc : IsCompact E) (hp : 0 < μ E)
    (hb : ∀ p ∈ E, ‖p‖ ≤ 1) (hf : Measurable f) (hl : uniformLight μ E)
    (ht : uniformTrace μ E f) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hg : Measurable h) (hv : ContinuousOn h E)
    (hq : ∀ c ∈ h '' E, ∃ u : ℂ → ℂ, squareApprox u ∧
      (∀ z ∈ Q 4, ‖u z‖ ≤ H) ∧ ∀ p ∈ E, ‖f p + u p‖ ≤ L * ‖h p-c‖) :
    ¬ logPolar (h '' E) := by
  have hi := hc.image_of_continuousOn hv
  have hu : ∀ᵐ w ∂(μ.restrict E).map h, w ∈ h '' E := by
    rw [ae_map_iff (p := fun w => w ∈ h '' E) hg.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem _ h
  have hw : 0 < (μ.restrict E).map h Set.univ := by
    rw [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hp
  obtain ⟨M,hM,hm⟩ := trace_gradient_bound hc.isClosed (nonempty_of_measure_ne_zero hp.ne') hl ht
  exact nonpolar_of_supported _ hw hi hu ENNReal.ofReal_ne_top
    (fun c h => polar_target_bound hc hb hf hl ht hm hM hH hL hg (hq c h))

end BandGap

end Directions
