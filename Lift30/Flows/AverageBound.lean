/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.Tactic.Linarith

/-!
# Bounded Birkhoff averages and their invariant upper limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology
variable {X : Type*} {T : X → X} {f : X → ℝ} {C : ℝ}

/-- The value is defined at every sample, including exceptional orbits. -/
def upper (T : X → X) (f : X → ℝ) (x : X) : ℝ :=
  limsup (fun n => birkhoffAverage ℝ T f n x) atTop

theorem abs_average_le (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) (n : ℕ) :
    |birkhoffAverage ℝ T f n x| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x)
  by_cases hn : n = 0
  · simpa [hn, birkhoffAverage]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn'),
    inv_mul_le_iff₀ hn', birkhoffSum]
  exact (abs_sum_le_sum_abs ..).trans <| (sum_le_sum fun i _ => hf (T^[i] x)).trans
    (by simp)

theorem bounded_above (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => birkhoffAverage ℝ T f n x) :=
  isBoundedUnder_of_eventually_le <| Eventually.of_forall fun n =>
    (abs_le.mp (abs_average_le hf T x n)).2

theorem bounded_below (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => birkhoffAverage ℝ T f n x) :=
  isBoundedUnder_of_eventually_ge <| Eventually.of_forall fun n =>
    (abs_le.mp (abs_average_le hf T x n)).1

theorem abs_upper_le (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) :
    |upper T f x| ≤ C := by
  have ha := bounded_above hf T x
  have hb := bounded_below hf T x
  exact abs_le.mpr ⟨(le_liminf_of_le ha.isCoboundedUnder_ge <| Eventually.of_forall fun n =>
    (abs_le.mp (abs_average_le hf T x n)).1).trans (liminf_le_limsup ha hb),
    limsup_le_of_le hb.isCoboundedUnder_le <| Eventually.of_forall fun n =>
      (abs_le.mp (abs_average_le hf T x n)).2⟩

theorem upper_invariant (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) :
    upper T f (T x) = upper T f x := by
  have h : Bornology.IsBounded (Set.range f) := by
    refine Metric.isBounded_range_iff.mpr ⟨C + C, fun a b => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hf a) (hf b))
  have ht := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ h T x
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (bounded_below hf T (T x)).isCoboundedUnder_le
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),
      eventually_lt_of_limsup_lt (lt_add_of_pos_right (upper T f x) (half_pos hε))
        (bounded_above hf T x)] with n hn hn'
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (bounded_below hf T x).isCoboundedUnder_le
    filter_upwards [ht.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε))),
      eventually_lt_of_limsup_lt (lt_add_of_pos_right (upper T f (T x)) (half_pos hε))
        (bounded_above hf T (T x))] with n hn hn'
    linarith

theorem upper_iterate (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) (n : ℕ) :
    upper T f (T^[n] x) = upper T f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', upper_invariant hf, ih]

variable [MeasurableSpace X]

theorem measurable_upper (hT : Measurable T) (hf : Measurable f) :
    Measurable (upper T f) :=
  Measurable.limsup (f := fun n => birkhoffAverage ℝ T f n)
    (fun _ => measurable_birkhoffAverage hT hf)

theorem integrable_of_bound {μ : Measure X} [IsFiniteMeasure μ]
    (hm : Measurable f) (hf : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall <| by simpa only [Real.norm_eq_abs] using hf)

end Directions.BandGap.Lift.Average
