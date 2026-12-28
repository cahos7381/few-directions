module

public import Directions.Rigidity.BandGapQuantileKernel

/-!
# The scalar target is the abscissa and its observation marginal is dominated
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

variable {L : ℝ} {κ : ℂ × ℝ → Measure ℂ}


def endpointAbscissa (e : ℂ × ℂ) := (slopeData e,e.2.re)

def lineTarget (w : (ℂ × ℝ) × ℝ) : ℂ :=
  ⟨w.2,w.1.2*(w.2-w.1.1.re)+w.1.1.im⟩

theorem endpoint_measurable : Measurable endpointAbscissa :=
  slope_data_measurable.prodMk (measurable_re.comp measurable_snd)

theorem line_target_measurable : Measurable lineTarget := by
  have he : lineTarget = fun w => (w.2:ℂ) +
      ((w.1.2*(w.2-w.1.1.re)+w.1.1.im : ℝ):ℂ)*Complex.I := by
    funext w
    apply Complex.ext <;> simp [lineTarget]
  rw [he]
  fun_prop

theorem slope_data_bound [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) :
    (μ.prod μ).map slopeData ≤ μ.prod γ := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.map_apply slope_data_measurable hs,Measure.prod_apply hs,
    Measure.prod_apply (slope_data_measurable hs)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with p hp
  have he := hp (Prod.mk p ⁻¹' S)
  rw [Measure.map_apply (slope_measurable p) (measurable_prodMk_left hs)] at he
  exact he

theorem endpoint_bound [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) :
    ((μ.prod μ).map endpointAbscissa).fst ≤ μ.prod γ := by
  rw [Measure.fst,Measure.map_map measurable_fst endpoint_measurable]
  exact slope_data_bound h

theorem endpoint_lower (h : ∀ᵐ q ∂μ, L ≤ q.re) :
    ∀ᵐ z ∂(μ.prod μ).map endpointAbscissa, L ≤ z.2 := by
  rw [ae_map_iff endpoint_measurable.aemeasurable
    (measurableSet_le measurable_const measurable_snd)]
  exact Measure.quasiMeasurePreserving_snd.ae h

end BandGap

end Directions
