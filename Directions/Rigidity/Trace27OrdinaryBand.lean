module

public import Directions.Rigidity.Trace27NullLevel

/-!
# Restoring ordinary slices to the complex plane
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

def offset (o : ℂ) (s : ℝ) (p : ℂ) := projection s p - projection s o

def band (o : ℂ) (s : ℝ) (J : Set ℝ) := offset o s ⁻¹' J

def certified (μ : Measure ℂ) (o : ℂ) (H s : ℝ) :=
  {t : ℝ | -t ∈ good (centered μ o) H s}

def eligible (μ : Measure ℂ) (o : ℂ) (H s : ℝ) :=
  band o s (certified μ o H s)

def rowSum (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (F : ℂ → ENNReal) (t : ℝ) :=
  ∫⁻ x, F (point o s t x) ∂row μ o H s t

theorem rowSum_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (hf : Measurable F) : Measurable (rowSum μ o H s F) :=
  variable_integral_meas (row_meas μ o H s)
    (hf.comp (point_meas o measurable_const measurable_fst measurable_snd))

theorem band_meas (o : ℂ) (s : ℝ) (hj : MeasurableSet J) :
    MeasurableSet (band o s J) :=
  ((projection_meas s).sub measurable_const) hj

theorem point_band (o : ℂ) (s t x : ℝ) (J : Set ℝ) :
    point o s t x ∈ band o s J ↔ t ∈ J := by
  simp [band,offset,projection_point]

theorem certified_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ) :
    MeasurableSet (certified μ o H s) := measurable_neg (good_meas _ _ _)

theorem certified_ae (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ) :
    ∀ᵐ t : ℝ,t ∈ certified μ o H s :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (good_ae hr hp s)

theorem eligible_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ) :
    MeasurableSet (eligible μ o H s) := band_meas _ _ (certified_meas _ _ _ _)

theorem restore_single (o p : ℂ) (s : ℝ) :
    point o s (incident s (SampleScreen.axis o p)).1
      (incident s (SampleScreen.axis o p)).2 = p := point_axis o p s

theorem rowSum_integral (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Measurable F) :
    (∫⁻ t,rowSum μ o H s F t) = ∫⁻ p in eligible μ o H s,F p ∂μ := by
  have hm : Measurable (fun z : ℝ × ℝ => F (point o s z.1 z.2)) :=
    hf.comp (point_meas o measurable_const measurable_fst measurable_snd)
  have he : SampleScreen.axis o ⁻¹' (intercept s ⁻¹' good (centered μ o) H s) =
      eligible μ o H s := by
    ext p
    simp only [eligible,band,offset,certified,mem_preimage,mem_ofPred_eq,← intercept_axis,neg_neg]
  unfold rowSum row
  rw [← projection_integral hr hp s hm,regularPlane]
  have hu := hm.comp (incident_meas s)
  have hv := setLIntegral_map (μ := μ) (intercept_measurable s (good_meas (centered μ o) H s))
    hu (axis_continuous o).measurable
  simp only [Function.comp_apply,restore_single,he] at hv
  exact hv

theorem rowSum_in (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Measurable F) (hj : MeasurableSet J) :
    (∫⁻ t in J,rowSum μ o H s F t) =
      ∫⁻ p in band o s J ∩ eligible μ o H s,F p ∂μ := by
  rw [← Measure.restrict_restrict (band_meas _ _ hj),← lintegral_indicator (band_meas _ _ hj),
    ← rowSum_integral hr hp s (hf.indicator (band_meas _ _ hj)),← lintegral_indicator hj]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ J
  · simp [rowSum,point_band,ht]
  · simp [rowSum,point_band,ht]

end LayerBridge

end Trace
end Directions
