module

public import Directions.Reduction.SlabGate

/-!
# Among submeasures of fixed mass, two equal outer tails maximize the distance energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}

theorem halves (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    μ.real (Set.Iic s) + μ.real (Set.Ioi s) = mass μ := by
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]
  unfold mass
  ring

theorem left_zero [IsFiniteMeasure μ] (h : Within μ a b) (ht : t < a) :
    μ.real (Set.Iic t) = 0 := by
  exact ((measureReal_eq_zero_iff (measure_lt_top _ _).ne).mpr (measure_eq_zero_iff_ae_notMem.mpr
    (h.mono fun _ he => not_le.mpr (ht.trans_le he.1))))

theorem right_zero [IsFiniteMeasure μ] (h : Within μ a b) (ht : b ≤ t) :
    μ.real (Set.Ioi t) = 0 := by
  exact ((measureReal_eq_zero_iff (measure_lt_top _ _).ne).mpr (measure_eq_zero_iff_ae_notMem.mpr
    (h.mono fun _ he => not_lt.mpr (he.2.trans ht))))

theorem lane_comp [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : mass μ = mass ν)
    {I J : Set ℝ} (ht : μ.real I + μ.real J = mass μ)
    (hu : ν.real I + ν.real J = mass ν)
    (hi : μ.real I ≤ ν.real I) (hj : ν.real I ≤ ν.real J) :
    μ.real I * μ.real J ≤ ν.real I * ν.real J := by
  have h : μ.real J = ν.real I + ν.real J - μ.real I := by linarith
  rw [h]
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hi.trans hj))]

theorem lane_optimal [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    [IsFiniteMeasure α] (hp : Within μ (-3 / 2) a) (hn : Within ν b (3 / 2))
    (hg : Within γ a b) (he : mass μ = mass ν)
    (hξ : α ≤ μ + ν + γ) (hm : mass α = mass (μ + ν)) (s : ℝ) :
    lane α s ≤ lane (μ + ν) s := by
  have upper (I : Set ℝ) : α.real I ≤ (μ + ν + γ).real I :=
    ENNReal.toReal_mono (measure_lt_top _ _).ne (hξ I)
  have hmass := halves (μ + ν) s
  rw [mass_add] at hmass
  unfold lane
  by_cases hs : s < b
  · have hl : (μ + ν).real (Set.Iic s) ≤ mass μ := by
      rw [measureReal_add_apply, left_zero hn hs, add_zero]
      exact measureReal_mono (Set.subset_univ _)
    by_cases hu : s < a
    · apply lane_comp hm (halves α s) (halves (μ + ν) s) _ (by linarith)
      have hx := upper (Set.Iic s)
      rwa [measureReal_add_apply, left_zero hg hu, add_zero] at hx
    · have hr : (μ + ν).real (Set.Ioi s) ≤ mass ν := by
        rw [measureReal_add_apply, right_zero hp (le_of_not_gt hu), zero_add]
        exact measureReal_mono (Set.subset_univ _)
      have eq : (μ + ν).real (Set.Iic s) = (μ + ν).real (Set.Ioi s) := by linarith
      have h := halves α s
      rw [hm, ← halves, eq] at h
      rw [eq]
      have h' : α.real (Set.Ioi s) = 2 * (μ + ν).real (Set.Ioi s) - α.real (Set.Iic s) := by
        linarith
      rw [h']
      linarith only [sq_nonneg (α.real (Set.Iic s) - (μ + ν).real (Set.Ioi s))]
  · by_cases hu : a ≤ s
    · have hr : (μ + ν).real (Set.Ioi s) ≤ mass ν := by
        rw [measureReal_add_apply, right_zero hp hu, zero_add]
        exact measureReal_mono (Set.subset_univ _)
      rw [mul_comm, mul_comm ((μ + ν).real (Set.Iic s))]
      apply lane_comp hm ((add_comm _ _).trans (halves α s))
        ((add_comm _ _).trans (halves (μ + ν) s)) _ (by linarith)
      have hx := upper (Set.Ioi s)
      rwa [measureReal_add_apply, right_zero hg (le_of_not_gt hs), add_zero] at hx
    · have hl := upper (Set.Iic s)
      have hr := upper (Set.Ioi s)
      rw [measureReal_add_apply, left_zero hg (lt_of_not_ge hu), add_zero] at hl
      rw [measureReal_add_apply, right_zero hg (le_of_not_gt hs), add_zero] at hr
      exact mul_le_mul hl hr measureReal_nonneg measureReal_nonneg

theorem optimal [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    [IsFiniteMeasure α] (hp : Within μ (-3 / 2) a) (hn : Within ν b (3 / 2))
    (hg : Within γ a b) (he : mass μ = mass ν)
    (hξ : α ≤ μ + ν + γ) (hm : mass α = mass (μ + ν))
    (hu : Bounded (μ + ν + γ)) : energy α α ≤ energy (μ + ν) (μ + ν) := by
  have hb : Bounded α := (show ∀ᵐ x ∂μ + ν + γ, -3 / 2 ≤ x ∧ x ≤ 3 / 2 from hu).filter_mono
    (ae_mono hξ)
  rw [cdf_energy hb, cdf_energy (within_sum.mp hu).1]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (lane_integrable α) (lane_integrable (μ + ν))
      (lane_optimal hp hn hg he hξ hm)) (by norm_num)

end Slab

end Directions
