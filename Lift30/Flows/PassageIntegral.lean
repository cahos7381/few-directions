/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageMean

/-!
# Measurability of the averaged pair tests for a variable row law
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row


variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E] {η : Ω → ProbabilityMeasure (ℝ × E)}

theorem double_integral {X : Type*} [MeasurableSpace X] {P : Ω → ProbabilityMeasure X}
    (hm : Measurable P) {f : X × X → ℝ} (hf : Measurable f) (hp : ∀ p, 0 ≤ f p) :
    Measurable (fun ω => ∫ p, f p ∂(P ω : Measure X).prod (P ω : Measure X)) := by
  have hE : EvalMeasurable (fun x => (P x : Measure X)) := fun _ hs =>
    (Measure.measurable_coe hs).comp (measurable_subtypeVal.comp hm)
  let F := fun p : X × X => ENNReal.ofReal (f p)
  have hF : Measurable F := hf.ennreal_ofReal
  have h₁ : Measurable (fun p : Ω × X => ∫⁻ y, F (p.2,y) ∂(P p.1 : Measure X)) :=
    (hE.comp (measurable_fst (β := X))).integral (fun _ => measure_ne_top _ _)
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have h₂ := (hE.integral (fun _ => measure_ne_top _ _) h₁).ennreal_toReal
  convert h₂ using 1
  funext x
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hf.aestronglyMeasurable,
    lintegral_prod F hF.aemeasurable]

theorem measurable_intensity (hη : Measurable η) (c : ℕ → ℝ × E) (n : ℕ) (p : ℕ × ℕ) :
    Measurable (fun x => ∫ q, pairHat c n p q ∂cellIntensity (η x : Measure (ℝ × E))) := by
  simp_rw [intensity_rate]
  apply double_integral hη
  · exact (continuous_abs.measurable.comp (measurable_snd.fst.sub measurable_fst.fst)).mul
      (continuous_pairHat ..).measurable
  exact fun q => mul_nonneg (abs_nonneg _) (pairHat_nonneg ..)

theorem measurable_single (hη : Measurable η) (c : ℕ → ℝ × E) (n k : ℕ) :
    Measurable (fun x => ∫ y, markWeight c n k y ∂(η x : Measure (ℝ × E))) := by
  have hm := (continuous_markWeight c n k).measurable
  have he := (Measure.measurable_lintegral hm.ennreal_ofReal).comp
    (measurable_subtypeVal.comp hη)
  convert he.ennreal_toReal using 1
  funext x
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (markWeight_nonneg c n k))
    hm.aestronglyMeasurable)

end Directions.BandGap.Lift.Passage
