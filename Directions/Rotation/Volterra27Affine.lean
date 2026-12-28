module

public import Directions.Rotation.Volterra27Normalized

/-!
# Transport of normalized tests under increasing affine changes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {γ p n : Measure ℝ} {a b t L : ℝ} {k : NNReal}

theorem push_pass [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    (ha : 0 ≤ a) (hL : k*a*L = 1)
    (ht : PassAt L γ p n t) :
    PassAt 1 (push k a b γ) (push k a b p) (push k a b n) (k*t) := by
  obtain ⟨α,hα,hm,he⟩ := ht
  have : IsFiniteMeasure α := isFiniteMeasure_of_le _ hα
  rw [PassAt,← push_plus]
  obtain ⟨hle,heq⟩ := push_split (a := a) (b := b) (k := k) hα
  refine ⟨push k a b α, hle, by rw [push_mass,hm], ?_⟩
  rw [heq,push_energy _ _ ha,push_energy _ _ ha,push_energy _ _ ha,push_energy _ _ ha]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℝ)^2*a by positivity)
  linarith only [hh,congrArg (fun x => (k:ℝ)*t*x) hL]

theorem tails_at_mass (ht : TailTests L γ) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0)
    (h : 0 < t) (ht' : t < mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))) :
    PassAt L γ (γ.restrict (Ioi x)) (γ.restrict (Iio y)) t := by
  let m := mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))
  have hm : 0 < m := h.trans ht'
  have he := ht _ _ hx hy (t/m) ⟨div_pos h hm,(div_lt_one hm).mpr ht'⟩
  rw [show t/m * (mass (γ.restrict (Ioi x)) + mass (γ.restrict (Iio y))) = t
    from div_mul_cancel₀ _ hm.ne'] at he
  exact he

theorem push_tails [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hk : 0 < (k:ℝ)) (ha : 0 < a) (hL : k*a*L = 1) (ht : TailTests L γ) :
    SplitTests (push k a b (γ.restrict (Ioi 0))) (push k a b (γ.restrict (Iio 0))) b := by
  intro u v hu hv w hw hw'
  have hx := div_nonneg (sub_nonneg.mpr hu) ha.le
  have hy := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) ha.le
  rw [push_upper _ ha,push_lower _ ha,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx),
    Measure.restrict_restrict_of_subset (Iio_subset_Iio hy),push_mass,push_mass,
    ← mul_add] at hw'
  rw [← push_plus,split_at_zero,push_upper _ ha,push_lower _ ha,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx),
    Measure.restrict_restrict_of_subset (Iio_subset_Iio hy)]
  have hh := tails_at_mass ht hx hy (div_pos hw hk) ((div_lt_iff₀' hk).mpr hw')
  have hu' := push_pass (b := b) ha.le hL hh
  rwa [mul_div_cancel₀ _ hk.ne'] at hu'

theorem push_pos (ha : 0 < a) (hp : ∀ᵐ x ∂p, 0 < x) (hc : ∀ᵐ x ∂p, |a*x+b| ≤ 1) :
    ∀ᵐ y ∂push k a b p, b < y ∧ y ≤ 1 := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le k)
  rw [ae_map_iff (affine_measurable a b).aemeasurable
    (show MeasurableSet {y : ℝ | b < y ∧ y ≤ 1} from measurableSet_Ioc)]
  filter_upwards [hp,hc] with x hx he
  exact ⟨lt_add_of_pos_left _ (mul_pos ha hx),(abs_le'.mp he).1⟩

theorem push_neg (ha : 0 < a) (hn : ∀ᵐ x ∂n, x < 0) (hc : ∀ᵐ x ∂n, |a*x+b| ≤ 1) :
    ∀ᵐ y ∂push k a b n, y < b ∧ -y ≤ 1 := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le k)
  rw [ae_map_iff (affine_measurable a b).aemeasurable
    (show MeasurableSet {y : ℝ | y < b ∧ -y ≤ 1} from
      measurableSet_Iio.inter (measurable_neg measurableSet_Iic))]
  filter_upwards [hn,hc] with x hx he
  exact ⟨add_lt_of_neg_left _ (mul_neg_of_pos_of_neg ha hx),(abs_le'.mp he).2⟩

end Directions.Volterra
