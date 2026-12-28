module

public import Directions.Reduction.Trace27Projection

/-!
# The incidence integration formula in the sx-y convention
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

variable {ρ : Measure (ℝ × ℝ)} {R : ℝ} {X : Set ℝ} {F : ℝ × ℝ → ENNReal}

def incident (s : ℝ) (p : ℝ × ℝ) := (-intercept s p,p.1)

theorem incident_meas (s : ℝ) : Measurable (incident s) :=
  (intercept_measurable s).neg.prodMk measurable_fst

theorem projection_integral [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) (hf : Measurable F) :
    (∫⁻ p,F (incident s p) ∂regularPlane ρ R s) =
      ∫⁻ t : ℝ,∫⁻ x,F (t,x) ∂field ρ R (s,t) := by
  let H := fun z : ℝ × ℝ => F (-z.1,z.2)
  have hh : Measurable H := hf.comp (measurable_fst.neg.prodMk measurable_snd)
  have hk : Measurable (fun b : ℝ => field ρ R (s,-b)) :=
    (field_meas ρ R).comp (measurable_const.prodMk measurable_neg)
  have ht : Measurable (fun t : ℝ => field ρ R (s,t)) :=
    (field_meas ρ R).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p,H (sectionPoint s p) ∂regularPlane ρ R s) = _
  rw [← lintegral_map hh (sectionPoint_meas s),projection_law hr hp s,
    joinLaw_integral hk hh]
  exact (Measure.measurePreserving_neg volume).lintegral_comp
    (variable_integral_meas ht hf)

theorem column_projection [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) (hx : MeasurableSet X) (hf : Measurable F) :
    (∫⁻ p in intercept s ⁻¹' good ρ R s,F (incident s p) ∂column ρ X) =
      ∫⁻ t : ℝ,∫⁻ x in X,F (t,x) ∂field ρ R (s,t) := by
  let H := (Prod.snd ⁻¹' X).indicator F
  have hh : Measurable H := hf.indicator (measurable_snd hx)
  have he : (column ρ X).restrict (intercept s ⁻¹' good ρ R s) =
      (regularPlane ρ R s).restrict (Prod.fst ⁻¹' X) := by
    rw [column,regularPlane,Measure.restrict_restrict' (measurable_fst hx),
      Measure.restrict_restrict (measurable_fst hx),inter_comm]
  have hu : (∫⁻ p,H (incident s p) ∂regularPlane ρ R s) =
      ∫⁻ p in Prod.fst ⁻¹' X,F (incident s p) ∂regularPlane ρ R s := by
    rw [← lintegral_indicator (measurable_fst hx)]
    apply lintegral_congr
    intro p
    by_cases h : p.1 ∈ X
    · exact (indicator_of_mem (show incident s p ∈ Prod.snd ⁻¹' X from h) F).trans
        (indicator_of_mem (show p ∈ Prod.fst ⁻¹' X from h) (fun p => F (incident s p))).symm
    · exact (indicator_of_notMem (show incident s p ∉ Prod.snd ⁻¹' X from h) F).trans
        (indicator_of_notMem (show p ∉ Prod.fst ⁻¹' X from h) (fun p => F (incident s p))).symm
  rw [he,← hu,projection_integral hr hp s hh]
  apply lintegral_congr
  intro t
  rw [← lintegral_indicator hx]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ X
  · exact (indicator_of_mem (show (t,x) ∈ Prod.snd ⁻¹' X from h) F).trans
      (indicator_of_mem h (fun x => F (t,x))).symm
  · exact (indicator_of_notMem (show (t,x) ∉ Prod.snd ⁻¹' X from h) F).trans
      (indicator_of_notMem h (fun x => F (t,x))).symm

end CutKernel

end Trace
end Directions
