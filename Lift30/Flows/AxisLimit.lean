/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSplit

/-!
# Vanishing tails and centered averages along an integer orbit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U : Axis Ω} {g : Ω → ℝ} {C : ℝ}

theorem Axis.Preserves.limit (hU : U.Preserves μ) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => U.avg g n x) atTop (𝓝 (upper U.pos g x)) := by
  filter_upwards [pointwise (hU 1) hg hb,
    reverse (hU 1) (hU (-1)) U.inverse U.inverse' hg hb] with x hp hm
  have ht := Rank.combine (fun i => g (U.move i x)) (a := upper U.pos g x)
    (by
      unfold Rank.ray
      simpa only [U.nat_move, birkhoffAverage, birkhoffSum, smul_eq_mul,
        Nat.cast_add, Nat.cast_one, Axis.neg, Axis.pos] using (tendsto_add_atTop_iff_nat 1).mpr hp)
    (by
      unfold Rank.ray
      simpa only [U.neg_move, birkhoffAverage, birkhoffSum, smul_eq_mul,
        Nat.cast_add, Nat.cast_one, Axis.neg, Axis.pos] using (tendsto_add_atTop_iff_nat 1).mpr hm)
  simp only [Directions.LatticeGap.ranks_card] at ht
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, Axis.avg, Axis.pos, LatticeGap.ranks, Tail.axis] using ht

omit [MeasurableSpace Ω] in
theorem upper_nonneg {T : Ω → Ω} (hb : ∀ x, |g x| ≤ C) (hp : ∀ x, 0 ≤ g x)
    (x : Ω) : 0 ≤ upper T g x := by
  apply le_limsup_of_frequently_le _ (bounded_above hb T x)
  apply Eventually.frequently
  refine Eventually.of_forall fun n => ?_
  rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hp _)

theorem upper_vanish {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (F n)) (hp : ∀ n x, 0 ≤ F n x) (hb : ∀ n x, F n x ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, (⨅ n, upper T (F n) x) = 0 := by
  have hb' (n : ℕ) (x : Ω) : |F n x| ≤ C := (abs_of_nonneg (hp n x)).le.trans (hb n x)
  have h (n : ℕ) (x : Ω) : 0 ≤ upper T (F n) x := upper_nonneg (hb' n) (hp n) x
  let q := fun x => ⨅ n, upper T (F n) x
  have hq (x : Ω) : 0 ≤ q x := le_ciInf (fun n => h n x)
  have hu (n : ℕ) (x : Ω) : q x ≤ upper T (F n) x :=
    ciInf_le ⟨0, by rintro _ ⟨i,rfl⟩; exact h i x⟩ n
  have hqi : Integrable q μ := integrable_of_bound (C := C)
    (Measurable.iInf fun n => measurable_upper hT.measurable (hm n))
    fun x => by
      rw [abs_of_nonneg (hq x)]
      exact (hu 0 x).trans (abs_le.mp (abs_upper_le (hb' 0) T x)).2
  apply (integral_eq_zero_iff_of_nonneg (f := q) hq hqi).mp
  refine le_antisymm ?_ (integral_nonneg hq)
  have hv := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := F) (f := fun _ => (0:ℝ)) (fun _ => C) (fun n => (hm n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb' n x) ht
  rw [integral_zero] at hv
  apply ge_of_tendsto hv
  refine Eventually.of_forall fun n => ?_
  rw [← integral_upper_eq hT (hm n) (hb' n)]
  exact integral_mono hqi (integrable_upper hT (hm n) (hb' n)) (hu n)

end Directions.BandGap.Lift.Average
