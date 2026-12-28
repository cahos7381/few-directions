module

public import Directions.Margin.Breeze28Pencils
public import Directions.Rotation.Kinetic27Lower

/-!
# Uniform horizontal bounds and the family of vertical shifts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Breeze

open Filter MeasureTheory Set Mantle Plex Frost Orchard Mast
open Sail Trace Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
open scoped Classical Topology
variable {μ Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {C α : ℝ}

open Kinetic

theorem vertical (h : Sift.Retained Q μ C α) :
    ∀ᵐ p ∂centered μ 0, |p.2| ≤ 512 := by
  apply (ae_map_iff (axis_continuous 0).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.2|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [h.cloud.compact] with p hp
  simpa [SampleScreen.axis] using (Complex.abs_im_le_norm p).trans hp

theorem shifted (μ : Measure ℂ) (a : ℝ) :
    lowered (centered μ 0) a = centered μ (a * I) := by
  have he : (fun p : ℝ × ℝ => (p.1,p.2-a)) ∘ SampleScreen.axis 0 =
      SampleScreen.axis (a * I) := by
    ext p <;> simp [SampleScreen.axis]
  rw [lowered,centered,centered,Measure.map_map (by fun_prop)
    (axis_continuous _).measurable,he]

theorem radius_shift (a : ℝ) : SampleScreen.radius (a * I) = 512 := by
  simp [SampleScreen.radius]

theorem chart_mass (Λ : Measure ℂ) : Slab.mass (chartLaw Λ) = Λ.real Set.univ := by
  rw [Slab.mass,chartLaw,map_measureReal_apply chart_meas MeasurableSet.univ,preimage_univ]

end BandGap.Breeze

end Directions
