module

public import Directions.Reduction.SlabSelection
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral of a cut equals the distance energy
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

abbrev frame : Measure ℝ := volume.restrict (Set.Icc (-2 : ℝ) 2)

def gate (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  (Set.Ico p.1 p.2).indicator 1 s

def lane (μ : Measure ℝ) (s : ℝ) : ℝ := μ.real (Set.Iic s) * μ.real (Set.Ioi s)

theorem gate_integrable [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry gate) ((μ.prod ν).prod frame) := by
  let E : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ≤ p.2 ∧ p.2 < p.1.2}
  have he : MeasurableSet E :=
    (measurableSet_le measurable_fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  exact (integrable_const (1 : ℝ)).indicator he

theorem gate_at [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ) :
    (∫ p, gate p s ∂μ.prod ν) = μ.real (Set.Iic s) * ν.real (Set.Ioi s) := by
  have h : (fun p => gate p s) =
      ((Set.Iic s) ×ˢ (Set.Ioi s)).indicator (1 : ℝ × ℝ → ℝ) := rfl
  rw [h, integral_indicator_one (measurableSet_Iic.prod measurableSet_Ioi),
    measureReal_prod_prod]

theorem gate_length (h : -3 / 2 ≤ x ∧ x ≤ 3 / 2) (k : -3 / 2 ≤ z ∧ z ≤ 3 / 2) :
    (∫ s, gate (x,z) s ∂frame) = max (z - x) 0 := by
  have hs : Set.Ico x z ⊆ Set.Icc (-2 : ℝ) 2 :=
    fun _ h' => ⟨(le_trans (by norm_num) h.1).trans h'.1,
      h'.2.le.trans (k.2.trans (by norm_num))⟩
  change (∫ s, (Set.Ico x z).indicator (1 : ℝ → ℝ) s ∂frame) = _
  rw [integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hs, Real.volume_real_Ico]

theorem gate_swap (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ x, ∫ y, ∫ s, gate (x,y) s ∂frame ∂ν ∂μ) =
    ∫ s, μ.real (Set.Iic s) * ν.real (Set.Ioi s) ∂frame := by
  have hi := gate_integrable (μ := μ) (ν := ν)
  have ho : Integrable (fun p => ∫ s, gate p s ∂frame) (μ.prod ν) :=
    hi.integral_prod_left
  rw [← integral_prod (fun p => ∫ s, gate p s ∂frame) ho, integral_integral_swap hi]
  simp_rw [gate_at]

theorem lane_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (lane μ) frame := by
  have hi : Integrable (fun s => ∫ p, gate p s ∂μ.prod μ) frame :=
    (gate_integrable (μ := μ) (ν := μ)).integral_prod_right
  simp_rw [gate_at] at hi
  exact hi

theorem gate_value [IsFiniteMeasure μ] (hμ : Bounded μ)
    (hx : -3 / 2 ≤ x ∧ x ≤ 3 / 2) :
    value μ x = (∫ y, ∫ s, gate (x,y) s ∂frame ∂μ) +
      (∫ y, ∫ s, gate (y,x) s ∂frame ∂μ) := by
  have h1 : (fun y : ℝ => ∫ s, gate (x,y) s ∂frame) =ᵐ[μ]
      (fun y => max (y - x) 0) := hμ.mono fun _ hy => gate_length hx hy
  have h2 : (fun y : ℝ => ∫ s, gate (y,x) s ∂frame) =ᵐ[μ]
      (fun y => max (x - y) 0) := hμ.mono fun _ hy => gate_length hy hx
  rw [integral_congr_ae h1, integral_congr_ae h2, ← MeasureTheory.integral_add]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    change |x - y| = max (y - x) 0 + max (x - y) 0
    rcases le_total x y with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  · apply (dist_integrable hμ x).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · apply (dist_integrable hμ x).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

theorem cdf_energy [IsFiniteMeasure μ] (hμ : Bounded μ) :
    energy μ μ = 2 * ∫ s, lane μ s ∂frame := by
  let F (x y : ℝ) := ∫ s, gate (x,y) s ∂frame
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (gate_integrable (μ := μ) (ν := μ)).integral_prod_left
  have h : value μ =ᵐ[μ] (fun x => (∫ y, F x y ∂μ) + ∫ y, F y x ∂μ) :=
    hμ.mono fun _ hx => gate_value hμ hx
  unfold energy
  have he : (∫ x, ∫ y, F x y ∂μ ∂μ) = ∫ s, lane μ s ∂frame := gate_swap μ μ
  have hx : Integrable (fun x => ∫ y, F x y ∂μ) μ := hi.integral_prod_left
  have hy : Integrable (fun x => ∫ y, F y x ∂μ) μ := hi.integral_prod_right
  rw [integral_congr_ae h, MeasureTheory.integral_add hx hy,
    ← integral_integral_swap hi, he, two_mul]

end Slab

end Directions
