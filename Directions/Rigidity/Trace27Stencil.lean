module

public import Directions.Rigidity.Trace27ProjectedMass

/-!
# Borel masks selecting arbitrary rows and horizontal pieces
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

def stencil (o : ℂ) (s : ℝ) (J X : Set ℝ) :=
  band o s J ∩ (fun p : ℂ => p.re-o.re) ⁻¹' X

theorem stencil_meas (o : ℂ) (s : ℝ) (hj : MeasurableSet J) (hx : MeasurableSet X) :
    MeasurableSet (stencil o s J X) :=
  (band_meas o s hj).inter ((Complex.continuous_re.measurable.sub measurable_const) hx)

theorem stencil_point (o : ℂ) (s t x : ℝ) (J X : Set ℝ) :
    point o s t x ∈ stencil o s J X ↔ t ∈ J ∧ x ∈ X := by
  rw [stencil,mem_inter_iff,point_band,mem_preimage]
  simp [point]

omit [IsFiniteMeasure μ] in
theorem stencil_subset (hl : J ⊆ certified μ o H s) (X : Set ℝ) :
    stencil o s J X ⊆ eligible μ o H s := fun _ h => hl h.1

theorem stencil_union (o : ℂ) (s : ℝ) (J X Y : Set ℝ) :
    stencil o s J X ∪ stencil o s J Y = stencil o s J (X ∪ Y) := by
  simp [stencil,inter_union_distrib_left]

theorem stencil_disjoint (o : ℂ) (s : ℝ) (J : Set ℝ) (hd : Disjoint X Y) :
    Disjoint (stencil o s J X) (stencil o s J Y) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx.2 hy.2

theorem part_stencil (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (ht : t ∈ J) (hx : MeasurableSet X) :
    part μ o H s (mark (stencil o s J X)) t = (row μ o H s t).restrict X := by
  have h : weightAt o s t (mark (stencil o s J X)) = X.indicator 1 := by
    funext x
    by_cases h : x ∈ X <;> simp [weightAt,mark_weight,stencil_point,ht,h]
  rw [part,h,withDensity_indicator_one hx]

theorem part_outside (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (ht : t ∉ J) (X : Set ℝ) :
    part μ o H s (mark (stencil o s J X)) t = 0 := by
  have h : weightAt o s t (mark (stencil o s J X)) = 0 := by
    funext x
    simp [weightAt,mark_weight,stencil_point,ht]
  rw [part,h,withDensity_zero]

theorem part_union (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (ht : t ∈ J) (hx : MeasurableSet X) (hy : MeasurableSet Y) (hd : Disjoint X Y) :
    part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t =
      (row μ o H s t).restrict X + (row μ o H s t).restrict Y := by
  rw [stencil_union,part_stencil μ o H s ht (hx.union hy),Measure.restrict_union hd hy]

theorem part_union_outside (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (ht : t ∉ J) (X Y : Set ℝ) :
    part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t = 0 := by
  rw [stencil_union,part_outside μ o H s ht]

end LayerBridge

end Trace
end Directions
