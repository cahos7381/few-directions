module

public import Directions.Reduction.Trace27BoxMoment

/-!
# Physical endpoints in slope, intercept and horizontal coordinates
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X Y G : Set ℝ} {R : ℝ}
    {F : ℝ × ℝ → ENNReal}

def coordinates (p : Pair) := (label p,axes p)

theorem label_meas : Measurable label := by
  unfold label offset intercept direction slopeOf
  fun_prop

theorem coordinates_meas : Measurable coordinates := label_meas.prodMk measurable_axes

def physicalLaw (ρ : Measure (ℝ × ℝ)) (G : Set ℝ) :=
  ((ρ.prod ρ).restrict (direction ⁻¹' G)).map coordinates

instance physical_finite [IsFiniteMeasure ρ] (G : Set ℝ) :
    IsFiniteMeasure (physicalLaw ρ G) := by unfold physicalLaw; infer_instance

def readAxes (M : Measure Pair) (X Y : Set ℝ) (F : ℝ × ℝ → ENNReal) :=
  ∫⁻ z in Prod.snd ⁻¹' (X ×ˢ Y), F z.1 ∂M

theorem readAxes_indicator (M : Measure Pair) (X Y : Set ℝ)
    {W : Set (ℝ × ℝ)} (hw : MeasurableSet W) :
    readAxes M X Y (W.indicator (fun _ => 1)) = M (W ×ˢ (X ×ˢ Y)) := by
  have he : (fun z : Pair => W.indicator (fun _ => (1:ENNReal)) z.1) =
      (Prod.fst ⁻¹' W).indicator (fun _ => 1) := by
    ext z
    by_cases hz : z.1 ∈ W
    · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ Prod.fst ⁻¹' W from hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' W from hz)]
  rw [readAxes,he,lintegral_indicator (measurable_fst hw),lintegral_const,
    Measure.restrict_apply_univ,one_mul,Measure.restrict_apply (measurable_fst hw)]
  rfl

theorem physical_read [IsFiniteMeasure ρ] (hm : MeasurableSet G)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hf : Measurable F) :
    readAxes (physicalLaw ρ G) X Y F =
      ∫⁻ p, ∫⁻ q in slopeOf p ⁻¹' G, F (view (slopeOf p q,p)) ∂column ρ Y ∂column ρ X := by
  have he : (physicalLaw ρ G).restrict (Prod.snd ⁻¹' (X ×ˢ Y)) =
      (((column ρ X).prod (column ρ Y)).restrict (direction ⁻¹' G)).map coordinates := by
    rw [physicalLaw,Measure.restrict_map coordinates_meas (measurable_snd (hx.prod hy)),
      Measure.restrict_restrict' (measurable_direction hm),column,column,Measure.prod_restrict,
      Measure.restrict_restrict (measurable_direction hm),inter_comm]
    rfl
  have ht : Measurable ((direction ⁻¹' G).indicator (fun p => F (label p))) :=
    (hf.comp label_meas).indicator (measurable_direction hm)
  rw [readAxes,he,lintegral_map (show Measurable (fun z : Pair => F z.1)
      from hf.comp measurable_fst) coordinates_meas]
  change (∫⁻ p in direction ⁻¹' G,F (label p) ∂(column ρ X).prod (column ρ Y)) = _
  rw [← lintegral_indicator (measurable_direction hm),lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro p
  rw [← lintegral_indicator (slope_meas p hm)]
  apply lintegral_congr
  intro q
  by_cases h : slopeOf p q ∈ G
  · rw [indicator_of_mem (show (p,q) ∈ direction ⁻¹' G from h),
      indicator_of_mem (show q ∈ slopeOf p ⁻¹' G from h)]
    rfl
  · rw [indicator_of_notMem (show (p,q) ∉ direction ⁻¹' G from h),
      indicator_of_notMem (show q ∉ slopeOf p ⁻¹' G from h)]

theorem physical_area [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hg : Apart X Y) (hx : MeasurableSet X) (hy : Horizon Y)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume) (hf : Measurable F) :
    readAxes (physicalLaw ρ G) X Y F =
      ∫⁻ z in admissible G, boxMoment (field ρ R z) X Y * F z ∂parameterArea := by
  rw [physical_read hm hx hy.meas hf,← box_area hr hp G hx hy.meas hf]
  apply lintegral_congr_ae
  filter_upwards [angular_integral hr hp ho hg hx hy hm ha] with p ht
  exact ht (fun s => F (view (s,p))) (hf.comp (view_meas.comp
    (measurable_id.prodMk measurable_const)))

end CutKernel

end Trace
end Directions
