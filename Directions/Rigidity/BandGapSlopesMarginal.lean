module

public import Directions.Rigidity.BandGapSlopesExchange

/-!
# The angle marginal has density equal to the total conditional mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


def pairSlopes (μ : Measure ℂ) :=
  (μ.prod μ).map (fun e => slope e.1 e.2)

def slopeMass (μ : Measure ℂ) (κ : ℂ × ℝ → Measure ℂ) (v : ℝ) :=
  ∫⁻ p, κ (p,v) Set.univ ∂μ

theorem slope_mass_measurable [IsFiniteMeasure μ] (h : SlopeLaw μ γ κ) :
    Measurable (slopeMass μ κ) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (slope_law_measurable h)).lintegral_prod_left'

theorem pair_slopes_weight [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (h : SlopeLaw μ γ κ) : pairSlopes μ = γ.withDensity (slopeMass μ κ) := by
  ext S hs
  rw [pairSlopes,Measure.map_apply slope_joint_measurable hs,withDensity_apply _ hs]
  have he : (fun e : ℂ × ℂ => slope e.1 e.2) ⁻¹' S =
      slopeObservation ⁻¹' ((Set.univ ×ˢ S) ×ˢ Set.univ) := by
    ext e
    simp [slopeObservation,slopeData]
  rw [he,slope_law_product h (MeasurableSet.univ.prod hs) MeasurableSet.univ,
    setLIntegral_prod_symm (fun u => κ u Set.univ)
      (((Measure.measurable_coe MeasurableSet.univ).comp (slope_law_measurable h)).aemeasurable),
    Measure.restrict_univ]
  rfl

theorem slope_mass_ne [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, slopeMass μ κ v ≠ 0 := by
  apply ha.ae_le
  change ∀ᵐ v ∂pairSlopes μ, slopeMass μ κ v ≠ 0
  rw [pair_slopes_weight h,ae_withDensity_iff (slope_mass_measurable h)]
  exact Eventually.of_forall fun _ hh => hh

end BandGap

end Directions
