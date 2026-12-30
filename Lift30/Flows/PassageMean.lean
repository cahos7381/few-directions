/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPaired
public import Lift30.Flows.PassageTimes

/-!
# A bounded continuous partner test and the ordered crossing measure
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {ν : ProbabilityMeasure (ℝ × E)} {c : ℕ → ℝ × E} {n : ℕ} {p : ℕ × ℕ}


abbrev Clip := Set.Icc (-1:ℝ) 1

def trim (x : ℝ) : Clip := Set.projIcc _ _ (by norm_num : (-1:ℝ) ≤ 1) x

theorem trim_eq {x : ℝ} (hx : |x| ≤ 1) : (trim x : ℝ) = x := by
  rw [trim,Set.projIcc_of_mem _ (abs_le.mp hx)]

theorem trim_bound (x : ℝ) : |(trim x:ℝ)| ≤ 1 := abs_le.mpr (trim x).property

theorem continuous_trim : Continuous trim := continuous_projIcc (h := by norm_num)

def rate (c : ℕ → ℝ × E) (n : ℕ) (p : ℕ × ℕ) (a b : ℝ × E) :=
  |(trim b.1:ℝ)-(trim a.1:ℝ)| * pairHat c n p (a,b)

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem rate_cont : Continuous (uncurry (rate c n p)) := by
  unfold uncurry rate
  exact (((continuous_trim.comp continuous_snd.fst).subtypeVal.sub
    (continuous_trim.comp continuous_fst.fst).subtypeVal).abs).mul (continuous_pairHat ..)

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem rate_bound (a b : ℝ × E) : |rate c n p a b| ≤ 2 := by
  rw [rate,abs_mul,abs_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pairHat_bound ..)).trans ?_
  exact (abs_sub _ _).trans ((add_le_add (trim_bound _) (trim_bound _)).trans (by norm_num))

def partnerMean (c : ℕ → ℝ × E) (n : ℕ) (p : ℕ × ℕ) (ν : ProbabilityMeasure (ℝ × E))
    (a : ℝ × E) := ∫ b, rate c n p a b ∂(ν : Measure (ℝ × E))

omit [BorelSpace E] [ProperSpace E] in
theorem partnerBound (a : ℝ × E) : |partnerMean c n p ν a| ≤ 2 := by
  have he := norm_integral_le_of_norm_le_const (μ := (ν : Measure (ℝ × E)))
    (f := rate c n p a) (C := 2) (ae_of_all _ fun b =>
      (Real.norm_eq_abs _).le.trans (rate_bound _ _))
  simpa [partnerMean,Real.norm_eq_abs,Measure.real] using he

theorem partnerCont : Continuous (partnerMean c n p ν) := by
  apply continuous_of_dominated (bound := fun _ => (2:ℝ)) _ _ (integrable_const 2)
  · exact ae_of_all _ fun b => rate_cont.comp (continuous_id.prodMk continuous_const)
  · exact fun a => (rate_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact fun a => ae_of_all _ fun b => (Real.norm_eq_abs _).le.trans (rate_bound a b)

def partnerTest (c : ℕ → ℝ × E) (n : ℕ) (p : ℕ × ℕ) (ν : ProbabilityMeasure (ℝ × E)) :
    BoundedContinuousFunction (ℝ × E) ℝ :=
  .mkOfBound ⟨_,partnerCont (c := c) (n := n) (p := p) (ν := ν)⟩ 4 fun a b => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (partnerBound a) (partnerBound b)).trans (by norm_num))

omit [BorelSpace E] [ProperSpace E] in
theorem intensity_rate (μ : Measure (ℝ × E)) :
    (∫ q, pairHat c n p q ∂cellIntensity μ) =
      ∫ q, |q.2.1-q.1.1| * pairHat c n p q ∂μ.prod μ := by
  have hm : Measurable (fun q : Marks E => ENNReal.ofReal |q.2.1-q.1.1|) :=
    (continuous_abs.measurable.comp (measurable_snd.fst.sub measurable_fst.fst)).ennreal_ofReal
  rw [cellIntensity,swapIntensity,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

theorem partner_integral (hs : ∀ᵐ a ∂(ν : Measure (ℝ × E)), |a.1| ≤ 1) :
    (∫ a, partnerTest c n p ν a ∂(ν : Measure (ℝ × E))) =
      ∫ q, pairHat c n p q ∂cellIntensity (ν : Measure (ℝ × E)) := by
  rw [intensity_rate]
  have hi : Integrable (uncurry (rate c n p))
      ((ν : Measure (ℝ × E)).prod (ν : Measure (ℝ × E))) :=
    Average.integrable_of_bound rate_cont.measurable fun q => rate_bound q.1 q.2
  refine (integral_prod _ hi).symm.trans (integral_congr_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with q ha hb
  simp only [uncurry,rate,trim_eq ha,trim_eq hb]

end Directions.BandGap.Lift.Passage
