module

public import Addenda.Asymptotics.Escape28Plane
public import Directions.Reduction.Trace27RectExt

/-!
# Identifying the disk slices with the field in the moving-cut hypotheses
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic Trace.CutKernel Trace.Chord

variable {s a b r W d : ℝ} {X : Set ℝ}

theorem row_meas (a : ℝ) (hx : MeasurableSet X) :
    Measurable (fun z : Plane => row a z.1 z.2 X) := by
  have he (z : Plane) : row a z.1 z.2 X = ∫⁻ x in X, ink a (x,z.2+z.1*x) :=
    withDensity_apply _ hx
  simp_rw [he]
  apply Measurable.lintegral_prod_right
  exact (ink_meas a).comp (show Measurable (fun z : Plane × ℝ => (z.2,z.1.2+z.1.1*z.2)) by fun_prop)

theorem projection (a s : ℝ) (hx : MeasurableSet X) :
    projected (plane a) s X = volume.withDensity (fun b => row a s b X) := by
  ext Y hy
  let U := (intercept s ⁻¹' Y) ∩ (Prod.fst ⁻¹' X)
  have hu : MeasurableSet U := ((intercept_measurable _) hy).inter (measurable_fst hx)
  rw [projected,Measure.map_apply (intercept_measurable _) hy,
    Measure.restrict_apply ((intercept_measurable _) hy),plane,withDensity_apply _ hu,
    ← lintegral_indicator hu,Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (((ink_meas a).indicator hu).aemeasurable),withDensity_apply _ hy]
  have he (b : ℝ) : row a s b X = ∫⁻ x in X, ink a (x,b+s*x) := withDensity_apply _ hx
  have hf : Measurable (fun z : Plane => ink a (z.2,z.1+s*z.2)) :=
    (ink_meas a).comp (by fun_prop)
  simp_rw [he]
  rw [lintegral_lintegral_swap (μ := volume.restrict Y) (ν := volume.restrict X)
    (f := fun b x => ink a (x,b+s*x)) hf.aemeasurable,← lintegral_indicator hx]
  apply lintegral_congr
  intro x
  rw [← lintegral_add_right_eq_self (fun y : ℝ => U.indicator (ink a) (x,y)) (s*x)]
  by_cases hp : x ∈ X
  · rw [indicator_of_mem hp,← lintegral_indicator hy]
    apply lintegral_congr
    intro b
    by_cases hb : b ∈ Y <;> simp [U,indicator,intercept,hp,hb]
  rw [indicator_of_notMem hp]
  simp [U,indicator,hp]

theorem row_derivative (a s : ℝ) (hx : MeasurableSet X) :
    ∀ᵐ b : ℝ, DensityAt (projected (plane a) s X) b ((row a s b).real X) := by
  have hm := (row_meas a hx).comp (show Measurable (fun b : ℝ => (s,b)) from
    measurable_const.prodMk measurable_id)
  simp only [Function.comp_def] at hm
  filter_upwards [lineDensity_ae (projected (plane a) s X),Measure.rnDeriv_withDensity volume hm]
    with b hb he
  unfold lineDensity at hb
  rw [projection a s hx,he] at hb
  rwa [projection a s hx]

theorem row_ordinary (a : ℝ) :
    ∀ᵐ z ∂parameterArea, OrdinarySlice (plane a) z.1 (-z.2) (row a z.1 (-z.2)) := by
  have : Countable {X | Horizon X} := horizon_countable.to_subtype
  have hd (X : {X | Horizon X}) :
      ∀ᵐ z ∂parameterArea,
        DensityAt (projected (plane a) z.1 X.val) (-z.2) ((row a z.1 (-z.2)).real X.val) := by
    have hm : Measurable (fun z : Plane => (row a z.1 (-z.2)).real X.val) :=
      ((row_meas a X.property.meas).comp (measurable_fst.prodMk measurable_snd.neg)).ennreal_toReal
    apply (Measure.ae_prod_iff_ae_ae (mask_derivative_meas (plane a) X.property.meas hm)).mpr
    exact Eventually.of_forall fun s =>
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (row_derivative a s X.property.meas)
  exact (ae_all_iff.mpr hd).mono fun _ h X hx => h ⟨X,hx⟩

theorem field_equal (a : ℝ) :
    ∀ᵐ z ∂parameterArea, field (plane a) 1 z = row a z.1 (-z.2) := by
  filter_upwards [row_ordinary a,field_area zero_le_one (horizontal a)] with z hz he
  apply horizon_ext
  intro X hx
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    ((he X hx).unique (hz X hx))

theorem cut_input (a : ℝ) : CutInput (plane a) angles univ 1 := by
  have hh : ∀ᵐ z ∂parameterArea, lineDensity angles z.1 = cost z.1 :=
    Measure.quasiMeasurePreserving_fst.ae cost_ae
  filter_upwards [field_equal a,hh] with z hz hd
  intro _
  rw [hz,hd]
  exact row_tests a _ _

end Directions.BandGap.Escape28.Radial
