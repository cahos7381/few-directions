module

public import Directions.Rigidity.Trace27AffineBridge
public import Directions.Rigidity.Mantle27SlopeCharge
public import Directions.Reduction.Mantle27Fibre

/-!
# Reconstructing complex endpoints from centered slope and intercept coordinates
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

variable {μ : Measure ℂ} {S T : Set ℂ} {G : Set ℝ} {s t x : ℝ} {o p q : ℂ}

def projection (s : ℝ) (p : ℂ) := p.re*s-p.im

def point (o : ℂ) (s t x : ℝ) : ℂ := ⟨x+o.re,s*x-t+o.im⟩

def restore (o : ℂ) (w : Chord.Pair) :=
  (point o w.1.1 w.1.2 w.2.1,point o w.1.1 w.1.2 w.2.2)

def pairFrame (o : ℂ) := Prod.map (SampleScreen.axis o) (SampleScreen.axis o)

theorem projection_meas (s : ℝ) : Measurable (projection s) := by unfold projection; fun_prop

theorem point_meas (o : ℂ) {X : Type*} [MeasurableSpace X] {s t x : X → ℝ}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun u => point o (s u) (t u) (x u)) := by
  unfold point
  simp only [Complex.mk_eq_add_mul_I]; fun_prop

theorem restore_meas (o : ℂ) : Measurable (restore o) :=
  (point_meas o (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd)).prodMk
    (point_meas o (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd))

theorem frame_meas (o : ℂ) : Measurable (pairFrame o) :=
  (axis_continuous o).measurable.prodMap (axis_continuous o).measurable

theorem projection_point (o : ℂ) (s t x : ℝ) :
    projection s (point o s t x) = t + projection s o := by
  simp only [projection,point]
  ring

theorem intercept_axis (o p : ℂ) (s : ℝ) :
    -intercept s (SampleScreen.axis o p) = projection s p - projection s o := by
  simp only [intercept,projection,SampleScreen.axis]
  ring

theorem point_axis (o p : ℂ) (s : ℝ) :
    point o s (-intercept s (SampleScreen.axis o p)) (SampleScreen.axis o p).1 = p := by
  apply Complex.ext <;> simp only [point,intercept,SampleScreen.axis] <;> ring

theorem frame_direction (o p q : ℂ) :
    direction (pairFrame o (p,q)) = rawDirection p q := by
  simp only [direction,pairFrame,Prod.map,slopeOf,SampleScreen.axis,rawDirection,sub_sub_sub_cancel_right]
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem equal_projection (h : p.re ≠ q.re) :
    projection (rawDirection p q) p = projection (rawDirection p q) q := by
  unfold projection rawDirection
  field_simp [sub_ne_zero.mpr h]
  ring

theorem restore_frame (o : ℂ) (h : p.re ≠ q.re) :
    restore o (CutKernel.coordinates (pairFrame o (p,q))) = (p,q) := by
  have he : -intercept (rawDirection p q) (SampleScreen.axis o p) =
      -intercept (rawDirection p q) (SampleScreen.axis o q) := by
    rw [intercept_axis,intercept_axis,equal_projection h]
  apply Prod.ext
  · exact point_axis _ _ _
  · change point o (direction (pairFrame o (p,q))) (-intercept (direction (pairFrame o (p,q)))
      (SampleScreen.axis o p)) (SampleScreen.axis o q).1 = q
    rw [frame_direction,he,point_axis]

theorem slope_pair_event [IsFiniteMeasure μ] (o : ℂ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hg : MeasurableSet G) (hz : (0:ℝ) ∉ G) :
    slopePair μ S T G = physicalLaw (centered μ o) G (restore o ⁻¹' (S ×ˢ T)) := by
  have hw := restore_meas o (hS.prod hT)
  have hd : Measurable (Function.uncurry rawDirection) := by
    unfold Function.uncurry rawDirection
    fun_prop
  rw [slopePair,Measure.map_apply hd hg,Measure.restrict_apply (hd hg),physicalLaw,
    Measure.map_apply coordinates_meas hw,Measure.restrict_apply (coordinates_meas hw),
    centered,Measure.map_prod_map _ _ (axis_continuous o).measurable (axis_continuous o).measurable,
    ←pairFrame,Measure.map_apply (frame_meas o) ((coordinates_meas hw).inter (measurable_direction hg))]
  congr 1
  ext e
  rcases e with ⟨p,q⟩
  change (rawDirection p q ∈ G ∧ (p,q) ∈ S ×ˢ T ∧ p.re ≠ q.re) ↔
    (restore o (CutKernel.coordinates (pairFrame o (p,q))) ∈ S ×ˢ T ∧ direction (pairFrame o (p,q)) ∈ G)
  rw [frame_direction]
  by_cases h : p.re = q.re
  · have he : rawDirection p q = 0 := by rw [rawDirection,h,sub_self,div_zero]
    simp [he,hz]
  · rw [restore_frame o h]
    tauto

end LayerBridge

end Trace
end Directions
