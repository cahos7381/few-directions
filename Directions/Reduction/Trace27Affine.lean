module

public import Directions.Reduction.Trace27Unit

/-!
# Affine changes of scale and the signed distance obstruction
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {μ ν γ p n : Measure ℝ} {a b c t L : ℝ} {k : NNReal}

/-- Push the coordinate x to a*x+b and multiply mass by k. -/
abbrev push (k : NNReal) (a b : ℝ) (μ : Measure ℝ) :=
  k • μ.map (fun x => a * x + b)

theorem affine_measurable (a b : ℝ) : Measurable (fun x : ℝ => a * x + b) := by fun_prop

theorem push_plus (μ ν : Measure ℝ) :
    push k a b (μ + ν) = push k a b μ + push k a b ν := by
  unfold push
  rw [Measure.map_add _ _ (affine_measurable _ _), smul_add]

theorem push_mass (μ : Measure ℝ) : mass (push k a b μ) = k * mass μ := by
  unfold push mass
  rw [measureReal_nnreal_smul_apply, show (μ.map (fun x => a * x + b)).real univ = μ.real univ
    from mass_map μ (affine_measurable _ _)]

theorem push_first [IsFiniteMeasure μ] (hi : Integrable (fun x : ℝ => x) μ) :
    first (push k a b μ) = k * (a * first μ + b * mass μ) := by
  unfold first push mass
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    integral_map (affine_measurable a b).aemeasurable (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable,
    MeasureTheory.integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, mul_comm _ b]

theorem push_null [NullSingletonClass μ] (ha : 0 < a) :
    NullSingletonClass (push k a b μ) := by
  have hin : Function.Injective (fun x : ℝ => a * x + b) := by
    intro x y h
    exact mul_left_cancel₀ ha.ne' (add_right_cancel h)
  have : NullSingletonClass (μ.map (fun x : ℝ => a * x + b)) :=
    atomless_map (affine_measurable _ _) hin
  constructor
  intro x
  unfold push
  rw [smul_apply, measure_singleton x, smul_zero]

theorem push_value (μ : Measure ℝ) (ha : 0 ≤ a) (x : ℝ) :
    value (push k a b μ) (a * x + b) = (k * a) * value μ x := by
  unfold value push
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    integral_map (affine_measurable a b).aemeasurable
      (show Continuous (fun y : ℝ => |a * x + b - y|) by fun_prop).aestronglyMeasurable]
  simp_rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ha]
  rw [integral_const_mul, mul_assoc]

theorem value_sm [SFinite ν] : StronglyMeasurable (value ν) := by
  apply StronglyMeasurable.integral_prod_right (f := fun x y : ℝ => |x - y|)
  exact (show Continuous (fun z : ℝ × ℝ => |z.1 - z.2|) by fun_prop).stronglyMeasurable

theorem push_energy (μ ν : Measure ℝ) [IsFiniteMeasure ν] (ha : 0 ≤ a) :
    energy (push k a b μ) (push k a b ν) = ((k : ℝ) ^ 2 * a) * energy μ ν := by
  unfold energy
  rw [show push k a b μ = k • μ.map (fun x => a * x + b) from rfl,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    integral_map (affine_measurable a b).aemeasurable value_sm.aestronglyMeasurable]
  simp_rw [push_value ν ha]
  rw [integral_const_mul]
  ring

theorem push_split [IsFiniteMeasure μ] (h : μ ≤ ν) :
    push k a b μ ≤ push k a b ν ∧
    push k a b ν - push k a b μ = push k a b (ν - μ) := by
  have he : push k a b ν = push k a b (ν - μ) + push k a b μ := by
    rw [← push_plus, Measure.sub_add_cancel_of_le h]
  rw [he, Measure.add_sub_cancel]
  exact ⟨Measure.le_add_left le_rfl, rfl⟩

theorem push_upper (μ : Measure ℝ) (ha : 0 < a) :
    (push k a b μ).restrict (Ioi c) = push k a b (μ.restrict (Ioi ((c - b) / a))) := by
  have hp : (fun x : ℝ => a * x + b) ⁻¹' Ioi c = Ioi ((c - b) / a) := by
    ext x
    change c < a * x + b ↔ (c - b) / a < x
    rw [div_lt_iff₀ ha, mul_comm x a, sub_lt_iff_lt_add]
  unfold push
  rw [Measure.restrict_smul, Measure.restrict_map (affine_measurable _ _) measurableSet_Ioi, hp]

theorem push_lower (μ : Measure ℝ) (ha : 0 < a) :
    (push k a b μ).restrict (Iio c) = push k a b (μ.restrict (Iio ((c - b) / a))) := by
  have hp : (fun x : ℝ => a * x + b) ⁻¹' Iio c = Iio ((c - b) / a) := by
    ext x
    change a * x + b < c ↔ x < (c - b) / a
    rw [lt_div_iff₀ ha, mul_comm x a, lt_sub_iff_add_lt]
  unfold push
  rw [Measure.restrict_smul, Measure.restrict_map (affine_measurable _ _) measurableSet_Iio, hp]

/-- A failure at an arbitrary directional density budget L. -/
def FailsAt (L : ℝ) (γ p n : Measure ℝ) (t : ℝ) : Prop :=
  ∀ α : Measure ℝ, α ≤ p + n → mass α = t →
    L * t + (energy p p + energy n n) / 2 <
    energy α γ + energy α (p + n - α)

theorem pull_failure [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    (hk : 0 < (k : ℝ)) (ha : 0 < a) (hL : k * a * L ≤ 3 / 2)
    (h : Fails (push k a b γ) (push k a b p) (push k a b n) (k * t)) :
    FailsAt L γ p n t := by
  intro α hα ht
  have : IsFiniteMeasure α := isFiniteMeasure_of_le (p + n) hα
  obtain ⟨hle, he⟩ := push_split (a := a) (b := b) (k := k) hα
  unfold Fails at h
  rw [← push_plus] at h
  have hf := h (push k a b α) hle ((push_mass _).trans (congrArg (fun s : ℝ => (k : ℝ) * s) ht))
  rw [he, push_energy _ _ ha.le, push_energy _ _ ha.le, push_energy _ _ ha.le,
    push_energy _ _ ha.le] at hf
  have ht' : 0 ≤ t := ht ▸ mass_pos α
  have hab : 0 < (k : ℝ)^2 * a := by positivity
  apply lt_of_mul_lt_mul_left _ hab.le
  linarith only [hf, mul_le_mul_of_nonneg_right hL (mul_nonneg hk.le ht')]

theorem pull_tails [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    (hk : 0 < (k : ℝ)) (ha : 0 < a) (hL : k * a * L ≤ 3 / 2)
    (h : ∃ u v w : ℝ, b ≤ u ∧ v ≤ b ∧ 0 < w ∧
      w < mass ((push k a b p).restrict (Ioi u)) + mass ((push k a b n).restrict (Iio v)) ∧
      Fails (push k a b γ) ((push k a b p).restrict (Ioi u))
        ((push k a b n).restrict (Iio v)) w) :
    ∃ x y t : ℝ, 0 ≤ x ∧ y ≤ 0 ∧ 0 < t ∧
      t < mass (p.restrict (Ioi x)) + mass (n.restrict (Iio y)) ∧
      FailsAt L γ (p.restrict (Ioi x)) (n.restrict (Iio y)) t := by
  obtain ⟨u, v, w, hu, hv, hw, hw', hf⟩ := h
  rw [push_upper _ ha, push_lower _ ha, push_mass, push_mass] at hw'
  rw [push_upper _ ha, push_lower _ ha] at hf
  refine ⟨(u - b) / a, (v - b) / a, w / (k : ℝ),
    div_nonneg (sub_nonneg.mpr hu) ha.le, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) ha.le,
    div_pos hw hk, ?_, ?_⟩
  · rw [div_lt_iff₀ hk, mul_comm, mul_add]
    exact hw'
  · apply pull_failure (b := b) hk ha hL
    rw [mul_div_cancel₀ _ hk.ne']
    exact hf

end Trace
end Directions
