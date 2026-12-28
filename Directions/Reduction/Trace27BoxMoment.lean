module

public import Directions.Reduction.Trace27AngularLaw

/-!
# Integrating the slope density over the other endpoint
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

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X Y G : Set ℝ} {R s : ℝ}
    {F : ℝ × ℝ → ENNReal}

def boxMoment (μ : Measure ℝ) (X Y : Set ℝ) :=
  ∫⁻ x in X, ∫⁻ y in Y, ENNReal.ofReal |y-x| ∂μ ∂μ

theorem boxMoment_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (X Y : Set ℝ) :
    boxMoment μ X Y = ∫⁻ z in X ×ˢ Y, ENNReal.ofReal (len z) ∂μ.prod μ := by
  rw [← Measure.prod_restrict,lintegral_prod _ (by unfold len; fun_prop)]
  rfl

theorem boxMoment_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R : ℝ)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) :
    Measurable (fun z => boxMoment (field ρ R z) X Y) := by
  simp_rw [boxMoment_eq,← lintegral_indicator (hx.prod hy)]
  have hm : Measurable (fun w => ENNReal.ofReal (len w)) := by unfold len; fun_prop
  exact (Measure.measurable_lintegral (hm.indicator (hx.prod hy))).comp
    (measurable_square (field_meas ρ R))

def boxRead (ρ : Measure (ℝ × ℝ)) (R s : ℝ) (Y : Set ℝ) (z : ℝ × ℝ) :=
  ∫⁻ y in Y,ENNReal.ofReal |y-z.2| ∂field ρ R (s,z.1)

theorem boxRead_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R s : ℝ)
    (hy : MeasurableSet Y) : Measurable (boxRead ρ R s Y) := by
  have hk : Measurable (fun z : ℝ × ℝ => (field ρ R (s,z.1)).restrict Y) :=
    restrict_meas ((field_meas ρ R).comp (measurable_const.prodMk measurable_fst)) hy
  have hf : Measurable (fun z : (ℝ × ℝ) × ℝ => ENNReal.ofReal |z.2-z.1.2|) := by fun_prop
  exact variable_integral_meas hk hf

theorem box_integral [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) (hx : MeasurableSet X) (hy : MeasurableSet Y) (hf : Measurable F) :
    (∫⁻ p,visible ρ R Y (s,p) * F (view (s,p)) ∂column ρ X) =
      ∫⁻ t : ℝ,boxMoment (field ρ R (s,t)) X Y * F (s,t) := by
  let H := fun z : ℝ × ℝ => boxRead ρ R s Y z * F (s,z.1)
  have hh : Measurable H :=
    (boxRead_meas ρ R s hy).mul (hf.comp (measurable_const.prodMk measurable_fst))
  have he : (∫⁻ p,visible ρ R Y (s,p) * F (view (s,p)) ∂column ρ X) =
      ∫⁻ p in intercept s ⁻¹' good ρ R s,H (incident s p) ∂column ρ X := by
    rw [← lintegral_indicator (intercept_measurable s (good_meas _ _ _))]
    apply lintegral_congr
    intro p
    by_cases h : p ∈ intercept s ⁻¹' good ρ R s
    · rw [visible,indicator_of_mem (show (s,p) ∈ view ⁻¹' regular ρ R from h),
        indicator_of_mem h]
      rfl
    · rw [visible,indicator_of_notMem (show (s,p) ∉ view ⁻¹' regular ρ R from h),
        indicator_of_notMem h,zero_mul]
  rw [he,column_projection hr hp s hx hh]
  apply lintegral_congr
  intro t
  have hu : Measurable (fun x : ℝ => boxRead ρ R s Y (t,x)) :=
    (boxRead_meas ρ R s hy).comp (measurable_const.prodMk measurable_id)
  exact lintegral_mul_const (μ := (field ρ R (s,t)).restrict X) (F (s,t)) hu

theorem parameter_restrict (G : Set ℝ) :
    parameterArea.restrict (admissible G) = (volume.restrict G).prod volume := by
  have he : admissible G = G ×ˢ (univ : Set ℝ) := by
    ext p
    exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  rw [parameterArea,he,← Measure.prod_restrict,Measure.restrict_univ]

theorem box_area [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (G : Set ℝ) (hx : MeasurableSet X) (hy : MeasurableSet Y) (hf : Measurable F) :
    (∫⁻ p,∫⁻ s in G,visible ρ R Y (s,p) * F (view (s,p)) ∂volume ∂column ρ X) =
      ∫⁻ z in admissible G, boxMoment (field ρ R z) X Y * F z ∂parameterArea := by
  have hm : Measurable (Function.uncurry (fun p s =>
      visible ρ R Y (s,p) * F (view (s,p)))) :=
    ((visible_meas ρ R hy).mul (hf.comp view_meas)).comp measurable_swap
  have hw : Measurable (fun z => boxMoment (field ρ R z) X Y * F z) := (boxMoment_meas ρ R hx hy).mul hf
  rw [parameter_restrict,lintegral_prod _ hw.aemeasurable,
    lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun s => box_integral hr hp s hx hy hf

end CutKernel

end Trace
end Directions
