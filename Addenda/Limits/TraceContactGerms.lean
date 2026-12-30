module

public import Addenda.Limits.TraceContactSupport

/-!
# Analytic restrictions on the first-order lower supports of logarithmic potentials
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal Classical
variable {μ ν ξ η : Measure ℂ} {z x h a b : ℂ} {r s R A B C D δ ε : ℝ}
    {S T : Set ℂ} {F G : ℂ → ℂ} {L : ℂ × ℂ → ℂ}

theorem lowerSlope.unique [IsFiniteMeasure μ] (h : lowerSlope μ z a)
    (h' : lowerSlope μ z b) (hd : ZeroLineDensity μ z) : a = b :=
  tendsto_nhds_unique (slope_principal h hd) (slope_principal h' hd)

theorem slope_polar_null (μ : Measure ℂ) [IsFiniteMeasure μ] (L : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ a, lowerSlope μ p a ∧ (p,a) ∈ properTraceImage L T} = 0 := by
  refine measure_mono_null ?_ (proper_image_null μ L hs hp)
  rintro p ⟨hd,a,ha,hl⟩
  exact ⟨hd,a,hl,slope_principal ha hd⟩

theorem slope_polar_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (L : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ a, lowerSlope μ p a ∧ (p,a) ∈ properTraceImage L T}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (slope_polar_null μ L hs hp)
  exact fun _ h => ⟨h.2,h.1⟩

def minimumSites (μ : Measure ℂ) (F : ℂ → ℂ) :=
  {z | AnalyticAt ℂ F z ∧ (∀ᶠ x in 𝓝 z, LogRegular μ x) ∧
    IsLocalMin (fun x => planeLog μ x - (F x).re) z}

theorem local_minima_trace [IsFiniteMeasure μ] (hm : z ∈ minimumSites μ F)
    (hd : ZeroLineDensity μ z) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 (deriv F z)) :=
  slope_principal (slope_of_contact hm.2.1 hm.1.differentiableAt.hasDerivAt hm.2.2) hd

theorem local_minima_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ → ℂ) :
    μ {z ∈ minimumSites μ F | ZeroLineDensity μ z} = 0 := by
  have hh : AnalyticOnNhd ℂ (deriv F) (minimumSites μ F) := fun _ hz => hz.1.deriv
  refine measure_mono_null ?_ (analytic_level_null μ hh)
  exact fun _ h => ⟨h.1,h.2,local_minima_trace h.1 h.2⟩

theorem local_minima_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ → ℂ) :
    LengthCarried (μ.restrict (minimumSites μ F)) :=
  carried_of_ambient_positive μ (local_minima_null μ F)

end BandGap

end Directions
