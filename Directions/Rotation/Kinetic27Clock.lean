module

public import Directions.Rotation.Volterra27Atlas
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Finite absolutely continuous clocks and their densities
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {σ : Measure ℝ} {s t : ℝ} {f : ℝ → ℝ}

theorem density_nonneg (σ : Measure ℝ) (s : ℝ) : 0 ≤ lineDensity σ s :=
  ENNReal.toReal_nonneg

theorem density_integrable (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Integrable (lineDensity σ) volume := by
  apply integrable_toReal_of_lintegral_ne_top (σ.measurable_rnDeriv volume).aemeasurable
  have h := σ.withDensity_rnDeriv_le volume univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact ne_top_of_le_ne_top (by finiteness) h

theorem density_integral [IsFiniteMeasure σ] (ha : σ ≪ volume) {E : Set ℝ}
    (he : MeasurableSet E) : (∫ s in E, lineDensity σ s) = σ.real E := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (density_nonneg σ))
    (lineDensity_measurable σ).aestronglyMeasurable]
  have h : (∫⁻ s in E, σ.rnDeriv volume s) = σ E := by
    rw [← withDensity_apply _ he, σ.withDensity_rnDeriv_eq _ ha]
  rw [Measure.real, ← h]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (σ.rnDeriv_lt_top volume)] with s hs
  exact ENNReal.ofReal_toReal hs.ne

theorem cdf_increment [IsFiniteMeasure σ] (ha : σ ≪ volume) (hst : s ≤ t) :
    (∫ x in Ioc s t, lineDensity σ x) = lineCDF σ t - lineCDF σ s :=
  (density_integral ha measurableSet_Ioc).trans (lineCDF_Ioc hst)

theorem cdf_continuous [IsFiniteMeasure σ] (ha : σ ≪ volume) : Continuous (lineCDF σ) := by
  have : NullSingletonClass σ := ⟨fun x => ha (measure_singleton x)⟩
  exact lineCDF_cont σ

/-- A bounded continuous nondecreasing function represents increments of a
finite positive measure, even if the value at minus infinity is nonzero. -/
theorem stieltjes_exists {B : ℝ} (hm : Monotone f) (hc : Continuous f)
    (hb : ∀ s, |f s| ≤ B) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ s t : ℝ, s ≤ t →
      μ.real (Ioc s t) = f t - f s := by
  let g : StieltjesFunction ℝ := ⟨f,hm,fun _ => hc.continuousWithinAt⟩
  have hlo : BddBelow (range f) := ⟨-B,by rintro _ ⟨s,rfl⟩; exact (abs_le.mp (hb s)).1⟩
  have hhi : BddAbove (range f) := ⟨B,by rintro _ ⟨s,rfl⟩; exact (abs_le.mp (hb s)).2⟩
  refine ⟨g.measure, g.isFiniteMeasure (tendsto_atBot_ciInf hm hlo)
    (tendsto_atTop_ciSup hm hhi), ?_⟩
  intro s t hst
  rw [Measure.real,g.measure_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hm hst))

theorem stieltjes_hasDerivAt [IsFiniteMeasure σ] {s d : ℝ}
    (h : ∀ s t : ℝ, s ≤ t → σ.real (Ioc s t) = f t - f s)
    (hd : DensityAt σ s d) : HasDerivAt f d s := by
  have he : f = fun x => lineCDF σ x + (f 0 - lineCDF σ 0) := by
    ext x
    rcases le_total 0 x with hx|hx
    · linarith only [(lineCDF_Ioc (μ := σ) hx).symm.trans (h _ _ hx)]
    linarith only [(lineCDF_Ioc (μ := σ) hx).symm.trans (h _ _ hx)]
  rw [he]
  exact hd.add_const _

end Directions.Kinetic
