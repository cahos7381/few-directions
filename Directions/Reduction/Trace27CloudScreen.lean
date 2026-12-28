module

public import Directions.Reduction.Trace27CloudWeak

/-!
# The plane screen for a centered normalized sequence from the rigidity problem
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap CutKernel
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {φ : ℕ → ℕ} {F : ℕ → PlaneMap}
    {μ : Measure ℂ} {Λ : Measure ℝ} {C α : ℝ}

def radius (o : ℂ) := 512 + |o.re|

theorem radius_nonneg (o : ℂ) : 0 ≤ radius o := by unfold radius; positivity

theorem cloud_bound (hc : AffineCloud P φ F μ C α) (o : ℂ) :
    HorizontalBound (centered μ o) (radius o) := by
  apply (ae_map_iff (axis_continuous o).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [hc.cloud.compact] with p hp
  exact (abs_sub p.re o.re).trans
    (add_le_add ((Complex.abs_re_le_norm p).trans hp) le_rfl)

theorem cloud_sequence (hc : AffineCloud P φ F μ C α) : Sequence (moved P φ F) := by
  refine ⟨hc.cloud.size,?_⟩
  filter_upwards [hc.direction ((1:ℝ)/2) (by norm_num)] with i hi
  refine ⟨hc.regular i,Nat.zero_le _,?_,hc.nochief i⟩
  rw [show (3:ℝ)/2 + 1/2 = 2 by norm_num] at hi
  exact_mod_cast hi

theorem cloud_screen [IsFiniteMeasure Λ] (hc : AffineCloud P φ F μ C α)
    (hl : LabelUpper (moved P φ F) Λ) (o : ℂ) : PlaneScreen (centered μ o) Λ := by
  have := hc.probability
  have hn := axis_noLines hc.line o
  exact plane_screen (cloud_sequence hc) (sample_bands hc.limit hc.nonempty hn)
    (sample_internal hc.limit hc.nonempty hn) hl

theorem cloud_singularity [IsFiniteMeasure Λ] (hc : AffineCloud P φ F μ C α)
    (hl : LabelUpper (moved P φ F) Λ) (o : ℂ)
    (hv : ObservationBound (centered μ o) Λ) (hm : MatrixMinimum (centered μ o))
    (ha : RadialBound (centered μ o) Λ)
    (ht : CutInput (centered μ o) Λ univ (radius o)) :
    Λ ⟂ₘ volume := by
  have := hc.probability
  exact planar_singularity (radius_nonneg o) (cloud_bound hc o)
    (cloud_screen hc hl o) hv (axis_noLines hc.line o).center hm ha ht

end SampleScreen

end Trace
end Directions
