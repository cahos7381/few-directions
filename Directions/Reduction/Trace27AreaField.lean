module

public import Directions.Reduction.Trace27GridDerivative

/-!
# Projection derivatives hold jointly outside one area-null set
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

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X G : Set ℝ} {R : ℝ}

theorem projectedCDF_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hx : MeasurableSet X) (h : ℝ) :
    Measurable (fun z : ℝ × ℝ => lineCDF (projected ρ z.1 X) (-z.2+h)) := by
  let W := {w : Pair | intercept w.1.1 w.2 ≤ -w.1.2+h} ∩ {w : Pair | w.2.1 ∈ X}
  have hw : MeasurableSet W := by
    unfold W intercept
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurable_fst.comp measurable_snd) hx)
  have he : (fun z : ℝ × ℝ => lineCDF (projected ρ z.1 X) (-z.2+h)) =
      fun z => (ρ (Prod.mk z ⁻¹' W)).toReal := by
    ext z
    unfold lineCDF projected Measure.real
    rw [Measure.map_apply (intercept_measurable _) measurableSet_Iic,
      Measure.restrict_apply (intercept_measurable _ measurableSet_Iic)]
    rfl
  rw [he]
  exact (measurable_measure_prodMk_left hw).ennreal_toReal

theorem mask_derivative_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hx : MeasurableSet X) {m : ℝ × ℝ → ℝ} (hm : Measurable m) :
    MeasurableSet {z : ℝ × ℝ | DensityAt (projected ρ z.1 X) (-z.2) (m z)} := by
  simp only [DensityAt,secant_iff (lineCDF_mono _),GridBound,ofPred_forall,ofPred_exists]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  have hz := projectedCDF_meas ρ hx 0
  simp only [add_zero] at hz
  exact measurableSet_le ((show Continuous (fun x : ℝ => |x|) by fun_prop).measurable.comp
    (((projectedCDF_meas ρ hx q).sub hz).sub
      ((measurable_const (a := (q:ℝ))).mul hm))) measurable_const

theorem field_area [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hb : HorizontalBound ρ R) :
    ∀ᵐ z ∂parameterArea, OrdinarySlice ρ z.1 (-z.2) (field ρ R z) := by
  have : Countable {X | Horizon X} := horizon_countable.to_subtype
  have hd (X : {X | Horizon X}) :
      ∀ᵐ z ∂parameterArea, DensityAt (projected ρ z.1 X.val) (-z.2)
        ((field ρ R z).real X.val) := by
    have hm := ((Measure.measurable_coe X.property.meas).comp
      (field_meas ρ R)).ennreal_toReal
    apply (Measure.ae_prod_iff_ae_ae (mask_derivative_meas ρ X.property.meas hm)).mpr
    exact Eventually.of_forall fun s => (field_neg hr hb s).mono fun _ hs => hs _ X.property
  exact (ae_all_iff.mpr hd).mono fun _ h X hx => h ⟨X,hx⟩

def CutInput (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (G : Set ℝ) (R : ℝ) : Prop :=
  ∀ᵐ z ∂parameterArea, z ∈ admissible G →
    RationalTests (lineDensity Λ z.1) (field ρ R z)

theorem ordinary_field [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hb : HorizontalBound ρ R) (ht : CutInput ρ Λ G R) :
    OrdinaryData ρ Λ (field ρ R) G (lineDensity Λ) := by
  have hl : ∀ᵐ z ∂parameterArea, DensityAt Λ z.1 (lineDensity Λ z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (lineDensity_ae Λ)
  filter_upwards [hl,field_area hr hb,ht] with z hd ho hc
  exact fun hz => Or.inr ⟨ho,hd,hc hz⟩

end CutKernel

end Trace
end Directions
