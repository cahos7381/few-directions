module

public import Directions.Reduction.Trace27RectExt

/-!
# Projection disintegration restricted to the differentiable incidence set
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {R s : ℝ} {X U : Set ℝ}

def good (ρ : Measure (ℝ × ℝ)) (R s : ℝ) :=
  {b : ℝ | (s,-b) ∈ regular ρ R}

theorem good_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R s : ℝ) :
    MeasurableSet (good ρ R s) :=
  (measurable_const.prodMk measurable_neg) (regular_meas _ _)

theorem good_ae [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (s : ℝ) :
    ∀ᵐ b : ℝ, b ∈ good ρ R s :=
  (field_slice hr hp s).mono fun _ h => (regular_iff _ _ _ _).mpr h

theorem good_restrict [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) (hx : Horizon X) :
    (projected ρ s X).restrict (good ρ R s) =
      volume.withDensity (fun b => field ρ R (s,-b) X) := by
  let η := projected ρ s X
  have hz : (η.singularPart volume).restrict (good ρ R s) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [infinite_rate_ae η] with b hu
    intro hb
    exact hu.not_density (((regular_iff _ _ _ _).mp hb) X hx)
  have hu : ∀ᵐ b ∂volume.withDensity (η.rnDeriv volume), b ∈ good ρ R s :=
    (withDensity_absolutelyContinuous _ _).ae_le (good_ae hr hp s)
  change η.restrict _ = _
  rw [η.haveLebesgueDecomposition_add volume,Measure.restrict_add,hz,zero_add,
    Measure.restrict_eq_self_of_ae_mem hu]
  apply withDensity_congr_ae
  filter_upwards [lineDensity_ae η,field_slice hr hp s,η.rnDeriv_lt_top volume] with b hd hv ht
  have he := hd.unique (hv _ hx)
  change (η.rnDeriv volume b).toReal = (field ρ R (s,-b) X).toReal at he
  exact (ENNReal.toReal_eq_toReal_iff' ht.ne (measure_lt_top _ _).ne).mp he

def regularPlane (ρ : Measure (ℝ × ℝ)) (R s : ℝ) :=
  ρ.restrict (intercept s ⁻¹' good ρ R s)

def sectionPoint (s : ℝ) (p : ℝ × ℝ) := (intercept s p,p.1)

theorem sectionPoint_meas (s : ℝ) : Measurable (sectionPoint s) :=
  (intercept_measurable s).prodMk measurable_fst

instance finite_regularPlane [IsFiniteMeasure ρ] (R s : ℝ) :
    IsFiniteMeasure (regularPlane ρ R s) := by unfold regularPlane; infer_instance

theorem regularPlane_rect [IsFiniteMeasure ρ] (R s : ℝ) (hu : MeasurableSet U)
    (hx : MeasurableSet X) :
    (regularPlane ρ R s).map (sectionPoint s) (U ×ˢ X) =
      (projected ρ s X).restrict (good ρ R s) U := by
  rw [Measure.map_apply (sectionPoint_meas s) (hu.prod hx),
    regularPlane,Measure.restrict_apply ((sectionPoint_meas s) (hu.prod hx)),
    Measure.restrict_apply hu,projected,
    Measure.map_apply (intercept_measurable s) (hu.inter (good_meas _ _ _)),
    Measure.restrict_apply' (measurable_fst hx)]
  congr 1
  ext p
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem projection_law [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) : (regularPlane ρ R s).map (sectionPoint s) =
      joinLaw volume (fun b => field ρ R (s,-b)) := by
  have hk : Measurable (fun b : ℝ => field ρ R (s,-b)) :=
    (field_meas ρ R).comp (measurable_const.prodMk measurable_neg)
  apply rect_ext
  intro U hu X hx
  rw [regularPlane_rect R s hu hx.meas,good_restrict hr hp s hx,withDensity_apply _ hu,
    joinLaw_rect hk hu hx.meas]

end CutKernel

end Trace
end Directions
