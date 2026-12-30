/-
Few Directions Project. Apache-2.0.
-/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import Lift30.Flows.PassageRamp

/-!
# The length of the window between two velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {v g : C(K,ℝ)} {a : ℝ}


abbrev windowMeasure : Measure ℝ := volume.restrict (Set.Icc (-2:ℝ) 2)

theorem limit_slices (F : ℕ → C(ℝ × K,ℝ)) (L : ℝ × K → ℝ) (w : K → ℝ)
    (hb : ∀ n p, |F n p| ≤ 1) (he : ∀ p, ∀ᶠ n in atTop, F n p = L p)
    (hi : ∀ y, (∫ t, L (t,y) ∂windowMeasure) = w y) :
    Tendsto (fun n => ∫ p, F n p ∂(windowMeasure.prod ν)) atTop (𝓝 (∫ y, w y ∂ν)) := by
  let ρ := windowMeasure.prod ν
  have hm (n : ℕ) : AEStronglyMeasurable (F n) ρ :=
    (F n).continuous.aestronglyMeasurable
  have hl : ∀ᵐ p ∂ρ, Tendsto (fun n => F n p) atTop (𝓝 (L p)) :=
    ae_of_all _ fun p => tendsto_const_nhds.congr' ((he p).mono fun _ h => h.symm)
  have hL : Integrable L ρ := by
    refine (integrable_const (1:ℝ)).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
      (ae_of_all _ fun p => ?_)
    obtain ⟨n,hn⟩ := (he p).exists
    rw [Real.norm_eq_abs,← hn]
    exact hb n p
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm
    (integrable_const 1) (fun n => ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hb n p)) hl
  rw [integral_prod_symm L hL] at ht
  simp only [hi] at ht
  exact ht

theorem strip_inside {d : ℝ} (hd : |d| ≤ 2) :
    Set.Icc (min 0 d) (max 0 d) ⊆ Set.Icc (-2:ℝ) 2 :=
  Set.Icc_subset_Icc (le_min (by norm_num) (abs_le.mp hd).1) (max_le (by norm_num) (abs_le.mp hd).2)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem gap_bound (hv : ∀ y, |v y| ≤ 1) (ha : |a| ≤ 1) (y : K) : |v y-a| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hv y) ha).trans (by norm_num))

theorem low_limit (hv : ∀ y, |v y| ≤ 1) (ha : |a| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    Tendsto (fun n => ∫ p, low v g a n p ∂(windowMeasure.prod ν)) atTop
      (𝓝 (∫ y, |v y-a| * g y ∂ν)) := by
  let L := fun p : ℝ × K =>
    (Set.Ioo (min 0 (v p.2-a)) (max 0 (v p.2-a))).indicator (fun _ => g p.2) p.1
  refine limit_slices _ L _ ?_ (fun p => low_end v g a p.1 p.2) ?_
  · intro n p
    simp only [low,ContinuousMap.coe_mk,abs_mul,abs_of_nonneg (ramp_bounds n _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_bounds n _).2).trans (hg _)
  intro y
  dsimp only [L,windowMeasure]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset
    (Set.Ioo_subset_Icc_self.trans (strip_inside (gap_bound hv ha y))),
    setIntegral_const,Real.volume_real_Ioo,max_sub_min_eq_abs,sub_zero,max_eq_left (abs_nonneg _),
    smul_eq_mul]

theorem high_limit (hv : ∀ y, |v y| ≤ 1) (ha : |a| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    Tendsto (fun n => ∫ p, high v g a n p ∂(windowMeasure.prod ν)) atTop
      (𝓝 (∫ y, |v y-a| * g y ∂ν)) := by
  let L := fun p : ℝ × K =>
    (Set.Icc (min 0 (v p.2-a)) (max 0 (v p.2-a))).indicator (fun _ => g p.2) p.1
  refine limit_slices _ L _ ?_ (fun p => high_end v g a p.1 p.2) ?_
  · intro n p
    simp only [high,ContinuousMap.coe_mk,abs_mul,abs_of_nonneg (sub_nonneg.mpr (ramp_bounds n _).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (ramp_bounds n _).1)).trans (hg _)
  intro y
  dsimp only [L,windowMeasure]
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset (strip_inside (gap_bound hv ha y)),
    setIntegral_const,Real.volume_real_Icc,max_sub_min_eq_abs,sub_zero,max_eq_left (abs_nonneg _),
    smul_eq_mul]

end Directions.BandGap.Lift.Passage
