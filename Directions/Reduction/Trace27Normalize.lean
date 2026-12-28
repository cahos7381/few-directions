module

public import Directions.Reduction.Trace27Affine

/-!
# Centering, normalization, and endpoint bounds for an unscaled atomless trace
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {γ μ p n : Measure ℝ} {L D : ℝ}

/-- Radius moment about the original point, before centering the coordinate. -/
def radius (γ : Measure ℝ) : ℝ := ∫ x, |x| ∂γ

theorem integrable_coordinate (hd : 0 < radius γ) :
    Integrable (fun x : ℝ => x) γ := by
  rw [← integrable_norm_iff (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]
  by_contra hi
  exact hd.ne' (integral_undef hi)

theorem mass_pos_of_radius [IsFiniteMeasure γ] (hd : 0 < radius γ) : 0 < mass γ := by
  refine lt_of_le_of_ne (mass_pos γ) ?_
  intro he
  have hz : γ = 0 := by
    by_contra h
    exact Measure.measure_univ_ne_zero.mpr h ((measureReal_eq_zero_iff (by finiteness)).mp he.symm)
  rw [hz, radius, integral_zero_measure] at hd
  exact lt_irrefl _ hd

/-- Jensen's lower bound expressed in unnormalized coordinates. -/
theorem value_jensen [IsFiniteMeasure γ] (hi : Integrable (fun x : ℝ => x) γ) (x : ℝ) :
    |mass γ * x - first γ| ≤ value γ x := by
  have h := norm_integral_le_integral_norm (μ := γ) (fun y => x - y)
  rw [MeasureTheory.integral_sub (integrable_const x) hi, integral_const, smul_eq_mul] at h
  simpa only [Real.norm_eq_abs, value, mass, first] using h

theorem normalized_cap [IsFiniteMeasure γ] (hd : 0 < D)
    (hi : Integrable (fun x : ℝ => x) γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (hl : L ≤ 3 / 2 * D) :
    ∀ᵐ x ∂γ, |mass γ / D * x + -first γ / D| ≤ 3 / 2 := by
  filter_upwards [hv] with x hx
  rw [show mass γ / D * x + -first γ / D = (mass γ * x - first γ) / D by ring,
    abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact (value_jensen hi x).trans (hx.trans hl)

theorem split_at_zero (γ : Measure ℝ) [NullSingletonClass γ] :
    γ.restrict (Iio 0) + γ.restrict (Ioi 0) = γ := by
  rw [Measure.restrict_congr_set (μ := γ) Ioi_ae_eq_Ici, ← compl_Iio,
    Measure.restrict_add_restrict_compl measurableSet_Iio]

theorem half_moments (hi : Integrable (fun x : ℝ => x) γ)
    (he : n + p = γ) (hp : ∀ᵐ x ∂p, 0 < x) (hn : ∀ᵐ x ∂n, x < 0) :
    first γ = first n + first p ∧ radius γ = first p - first n := by
  have hip := hi.mono_measure (show p ≤ γ by rw [← he]; exact Measure.le_add_left le_rfl)
  have hin := hi.mono_measure (show n ≤ γ by rw [← he]; exact Measure.le_add_right le_rfl)
  constructor
  · rw [← he]
    exact integral_add_measure hin hip
  have he₁ : (∫ x, |x| ∂p) = first p := integral_congr_ae (hp.mono fun _ h => abs_of_pos h)
  have he₂ : (∫ x, |x| ∂n) = -first n := by
    unfold first
    rw [← integral_neg]
    exact integral_congr_ae (hn.mono fun _ h => abs_of_neg h)
  rw [← he, radius, integral_add_measure hin.abs hip.abs, he₁, he₂]
  ring

theorem upper_bound_push {k : NNReal} {a b : ℝ}
    (ha : 0 < a) (hp : ∀ᵐ x ∂p, 0 < x) (hc : ∀ᵐ x ∂p, |a * x + b| ≤ 3 / 2) :
    ∀ᵐ y ∂push k a b p, b < y ∧ y ≤ 3 / 2 := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le k)
  rw [ae_map_iff (affine_measurable a b).aemeasurable
    (show MeasurableSet {y : ℝ | b < y ∧ y ≤ 3 / 2} from measurableSet_Ioc)]
  filter_upwards [hp, hc] with x hx h
  exact ⟨lt_add_of_pos_left _ (mul_pos ha hx), (abs_le'.mp h).1⟩

theorem lower_bound_push {k : NNReal} {a b : ℝ}
    (ha : 0 < a) (hn : ∀ᵐ x ∂n, x < 0) (hc : ∀ᵐ x ∂n, |a * x + b| ≤ 3 / 2) :
    ∀ᵐ y ∂push k a b n, y < b ∧ -y ≤ 3 / 2 := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le k)
  rw [ae_map_iff (affine_measurable a b).aemeasurable
    (show MeasurableSet {y : ℝ | y < b ∧ -y ≤ 3 / 2} from
      measurableSet_Iio.inter (measurable_neg measurableSet_Iic))]
  filter_upwards [hn, hc] with x hx h
  exact ⟨add_lt_of_neg_left _ (mul_neg_of_pos_of_neg ha hx), (abs_le'.mp h).2⟩

/-- If the common center has zero inverse moment, both open sides have equal
mass. Scaling by total mass divided by the radius moment and translating by
the rescaled mean produces exactly the two means required by jamison_slice. -/
theorem centered_failure [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hc : ∀ᵐ x ∂γ, |mass γ / radius γ * x + -first γ / radius γ| ≤ 3 / 2)
    (hl : L ≤ 3 / 2 * radius γ) :
    ∃ x y t : ℝ, 0 ≤ x ∧ y ≤ 0 ∧ 0 < t ∧
      t < mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y)) ∧
      FailsAt L γ (γ.restrict (Ioi x)) (γ.restrict (Iio y)) t := by
  let p := γ.restrict (Ioi 0)
  let n := γ.restrict (Iio 0)
  let k : NNReal := ⟨(mass γ)⁻¹, inv_nonneg.mpr (mass_pos γ)⟩
  let a := mass γ / radius γ
  let b := -first γ / radius γ
  have hm := mass_pos_of_radius hd
  have hk' : (k : ℝ) = (mass γ)⁻¹ := rfl
  have hk : 0 < (k : ℝ) := inv_pos.mpr hm
  have ha : 0 < a := div_pos hm hd
  have hi := integrable_coordinate hd
  have he : n + p = γ := split_at_zero γ
  have hp : ∀ᵐ x ∂p, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hn : ∀ᵐ x ∂n, x < 0 := ae_restrict_mem measurableSet_Iio
  have hs : mass n + mass p = mass γ := (mass_add _ _).symm.trans (congrArg mass he)
  change mass p = mass n at hbal
  have hmp : mass p = mass γ / 2 := by linarith only [hs, hbal]
  have hmn : mass n = mass γ / 2 := hbal.symm.trans hmp
  obtain ⟨hsf, hdf⟩ := half_moments hi he hp hn
  have hpm : mass (push k a b p) = 1 / 2 := by
    rw [push_mass, hmp]
    change (mass γ)⁻¹ * (mass γ / 2) = 1 / 2
    field_simp
  have hnm : mass (push k a b n) = 1 / 2 := by
    rw [push_mass, ← hbal, ← push_mass (k := k) (a := a) (b := b)]
    exact hpm
  have hpf : 2 * first (push k a b p) = 1 := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self), hmp]
    rw [hk']
    dsimp [a, b]
    field_simp
    linarith only [hsf, hdf]
  have hnf : 2 * first (push k a b n) = -1 := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self), hmn]
    rw [hk']
    dsimp [a, b]
    field_simp
    linarith only [hsf, hdf]
  have hL : k * a * L ≤ 3 / 2 := by
    rw [show (k : ℝ) * a = 1 / radius γ by rw [hk']; dsimp [a]; field_simp]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hd]
    exact hl
  have : NullSingletonClass (push k a b p) := push_null ha
  have : NullSingletonClass (push k a b n) := push_null ha
  have hf := half_failure
    (upper_bound_push (k := k) ha hp (ae_restrict_of_ae hc))
    (lower_bound_push (k := k) ha hn (ae_restrict_of_ae hc)) hpm hnm hpf hnf
  rw [← push_plus, he] at hf
  obtain ⟨x, y, t, hx, hy, ht, ht', fail⟩ := pull_tails hk ha hL hf
  have hp' : p.restrict (Ioi x) = γ.restrict (Ioi x) :=
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx)
  have hn' : n.restrict (Iio y) = γ.restrict (Iio y) :=
    Measure.restrict_restrict_of_subset (Iio_subset_Iio hy)
  rw [hp', hn'] at ht' fail
  exact ⟨x, y, t, hx, hy, ht, ht', fail⟩

/-- The law is neither translated nor rescaled in the conclusion. In
particular a multiple s≥1 of the central trace is admissible directly. -/
theorem trace_failure [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L)
    (hl : L ≤ 3 / 2 * radius γ) :
    ∃ x y t : ℝ, 0 ≤ x ∧ y ≤ 0 ∧ 0 < t ∧
      t < mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y)) ∧
      FailsAt L γ (γ.restrict (Ioi x)) (γ.restrict (Iio y)) t :=
  centered_failure hd hbal (normalized_cap hd (integrable_coordinate hd) hv hl) hl

/-- Plain input form of the test in the trace argument. -/
def PassAt (L : ℝ) (γ p n : Measure ℝ) (t : ℝ) : Prop :=
  ∃ α : Measure ℝ, α ≤ p + n ∧ mass α = t ∧
    energy α γ + energy α (p + n - α) ≤
      L * t + (energy p p + energy n n) / 2

theorem rejects (h : FailsAt L γ p n D) (h' : PassAt L γ p n D) : False := by
  obtain ⟨α, hα, hd, he⟩ := h'
  exact (h α hα hd).not_ge he

/-- The unscaled interval inequality with a proportion parameter.
Half-lines are intervals and may be intersected with any box containing the law. -/
def TailTests (L : ℝ) (γ : Measure ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → y ≤ 0 → ∀ r ∈ Ioo (0 : ℝ) 1,
    PassAt L γ (γ.restrict (Ioi x)) (γ.restrict (Iio y))
      (r * (mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))))

theorem no_tail_tests [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (hl : L ≤ 3 / 2 * radius γ) :
    ¬TailTests L γ := by
  intro test
  obtain ⟨x, y, t, hx, hy, ht, ht', hf⟩ := trace_failure hd hbal hv hl
  let m := mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))
  have hm : 0 < m := ht.trans ht'
  have hr : t / m ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht hm, (div_lt_one hm).mpr ht'⟩
  have he := test x y hx hy _ hr
  rw [show t / m * (mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))) = t from
        div_mul_cancel₀ _ hm.ne'] at he
  exact rejects hf he

end Trace
end Directions
