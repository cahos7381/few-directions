module

public import Directions.Rigidity.Trace27OrdinaryBand

/-!
# Transporting an arbitrary dominated mass to almost every ordinary slice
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
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

theorem row_ae (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    {P : ℂ → Prop} (hm : MeasurableSet {p | P p}) (ha : ∀ᵐ p ∂μ, P p) :
    ∀ᵐ t : ℝ,∀ᵐ x ∂row μ o H s t,P (point o s t x) := by
  let W := {p | P p}ᶜ
  have hw : MeasurableSet W := hm.compl
  let F := W.indicator (1 : ℂ → ENNReal)
  have hf : Measurable F := measurable_one.indicator hw
  have hn : μ W = 0 := ae_iff.mp ha
  have hz : (∫⁻ t,rowSum μ o H s F t) = 0 := by
    rw [rowSum_integral hr hp s hf]
    simp [F,lintegral_indicator hw,Measure.restrict_apply hw,
      measure_mono_null (inter_subset_left (t := eligible μ o H s)) hn]
  filter_upwards [(lintegral_eq_zero_iff (rowSum_meas _ _ _ _ hf)).mp hz] with t ht
  have hh : Measurable (fun x => F (point o s t x)) :=
    hf.comp (point_meas _ measurable_const measurable_const measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hh).mp ht] with x hx
  by_contra h
  have hu : point o s t x ∈ W := h
  simp [F,hu] at hx

def part (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (f : ℂ → ℝ) (t : ℝ) := (row μ o H s t).withDensity (weightAt o s t f)

theorem weightAt_meas (o : ℂ) (s t : ℝ) (hf : Measurable f) :
    Measurable (weightAt o s t f) :=
  hf.ennreal_ofReal.comp (point_meas o measurable_const measurable_const measurable_id)

theorem part_apply (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (f : ℂ → ℝ) (t : ℝ) : part μ o H s f t univ =
      rowSum μ o H s (fun p => ENNReal.ofReal (f p)) t := by
  rw [part,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

theorem part_mono (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hl : f ≤ᵐ[μ] g) :
    ∀ᵐ t : ℝ,part μ o H s f t ≤ part μ o H s g t := by
  filter_upwards [row_ae hr hp s (measurableSet_le hf hg) hl] with t h
  exact withDensity_mono (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem part_one (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s t : ℝ) :
    part μ o H s (fun _ => 1) t = row μ o H s t := by
  have h : weightAt o s t (fun _ => 1) = 1 := by funext x; simp [weightAt]
  rw [part,h,withDensity_one]

theorem part_le (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Fraction μ f) : ∀ᵐ t : ℝ,part μ o H s f t ≤ row μ o H s t := by
  have h := part_mono (g := fun _ => 1) hr hp s hf.measurable measurable_const
    (hf.valid.mono fun _ hx => hx.2)
  simpa only [part_one] using h

theorem part_finite (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Fraction μ f) :
    ∀ᵐ t : ℝ,IsFiniteMeasure (part μ o H s f t) :=
  (part_le hr hp s hf).mono fun _ h => isFiniteMeasure_of_le _ h

end LayerBridge

end Trace
end Directions
