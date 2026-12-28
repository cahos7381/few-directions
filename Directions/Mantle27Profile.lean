module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A positive kernel from reciprocal shifts of a logarithm
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Even scalar evaluating a shifted logarithm over an interval. -/
def logJump (z : ℝ) := (1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)

/-- Unnormalized approximate identity for reciprocal shifts. -/
def profile (t : ℝ) := logJump t⁻¹

theorem logJump_even (z : ℝ) : logJump (-z) = logJump z := by
  unfold logJump
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem profile_even (t : ℝ) : profile (-t) = profile t := by
  unfold profile
  rw [inv_neg,logJump_even]

theorem logJump_continuous : Continuous logJump :=
  (Real.continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))

theorem profile_measurable : Measurable profile :=
  logJump_continuous.measurable.comp measurable_id.inv

theorem logJump_small {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1) :
    0 ≤ logJump z ∧ logJump z ≤ 2 * z^2 := by
  have h : 0 < 1 + z := by linarith only [h₀]
  have h' := sub_nonneg.mpr h₁
  unfold logJump
  constructor
  · linarith only [Real.self_sub_one_le_mul_log h.le,Real.self_sub_one_le_mul_log h']
  have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
  have h₄ : (1-z) * Real.log (1-z) ≤ (1-z)*((1-z)-1) := by
    rcases h'.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos e) h'
  linarith only [h₃,h₄]

theorem logJump_large {z : ℝ} (hz : 1 ≤ z) :
    0 < logJump z ∧ logJump z ≤ 2 + 2 * Real.log (1 + z) := by
  have hp : 1 < 1+z := by linarith only [hz]
  have he : logJump z = 2 * Real.log (1+z) +
      (z-1) * (Real.log (1+z)-Real.log (z-1)) := by
    unfold logJump
    rw [show 1-z = -(z-1) by ring,Real.log_neg_eq_log]
    ring
  have h : (z-1) * (Real.log (1+z)-Real.log (z-1)) ∈ Icc (0:ℝ) 2 := by
    rcases hz.eq_or_lt with e|e
    · simp [← e]
    have h₁ := sub_pos.mpr e
    have h₂ := zero_lt_one.trans hp
    refine ⟨mul_nonneg h₁.le (sub_nonneg.mpr (Real.log_le_log h₁ (by linarith))),?_⟩
    rw [← Real.log_div h₂.ne' h₁.ne']
    apply (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos h₂ h₁)) h₁.le).trans
    rw [mul_sub,mul_div_cancel₀ _ h₁.ne',mul_one]
    linarith
  rw [he]
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos zero_lt_two (Real.log_pos hp)) h.1
  linarith only [h.2]

theorem profile_nonneg (t : ℝ) : 0 ≤ profile t := by
  have e : profile t = profile |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,profile_even]
  rw [e]
  unfold profile
  rcases le_total |t|⁻¹ 1 with h|h
  · exact (logJump_small (inv_nonneg.mpr (abs_nonneg _)) h).1
  exact (logJump_large h).1.le

theorem profile_pos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < profile t :=
  (logJump_large (one_le_inv₀ ht.1 |>.mpr ht.2)).1

theorem profile_small {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    profile t ≤ (2 + 2 * Real.log 2) - 2 * Real.log t := by
  have ht₀ := ht.1
  have hh := (logJump_large (one_le_inv₀ ht₀ |>.mpr ht.2)).2
  have h₀ : 0 < 1 + t⁻¹ := by positivity
  have h₁ : 1 + t⁻¹ ≤ 2 / t := by
    rw [le_div_iff₀ ht₀,add_mul,inv_mul_cancel₀ ht₀.ne',one_mul]
    linarith only [ht.2]
  have h₂ := Real.log_le_log h₀ h₁
  rw [Real.log_div two_ne_zero ht₀.ne'] at h₂
  unfold profile
  linarith only [hh,h₂]

theorem profile_large {t : ℝ} (ht : 1 < t) :
    profile t ≤ 2 * t ^ (-(2:ℝ)) := by
  have h := zero_lt_one.trans ht
  rw [Real.rpow_neg h.le,Real.rpow_two,← inv_pow]
  exact (logJump_small (inv_nonneg.mpr h.le) ((inv_le_one₀ h).mpr ht.le)).2

theorem profile_integrable : Integrable profile := by
  have hi : IntegrableOn profile (Ioc (0:ℝ) 1) := by
    have h₁ : Integrable (fun _ => 2 + 2 * Real.log 2) (volume.restrict (Ioc (0:ℝ) 1)) :=
      integrableOn_const
    have h₂ : Integrable Real.log (volume.restrict (Ioc (0:ℝ) 1)) :=
      intervalIntegral.intervalIntegrable_log'.1
    apply (h₁.sub' (h₂.const_mul 2)).mono' profile_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (profile_nonneg _)]
    exact profile_small ht
  have hj : IntegrableOn profile (Ioi (1:ℝ)) := by
    have h₀ : Integrable (fun t : ℝ => t ^ (-(2:ℝ))) (volume.restrict (Ioi 1)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    apply (h₀.const_mul 2).mono' profile_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (profile_nonneg _)]
    exact profile_large ht
  have hpos := hi.union hj
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hpos
  have hneg := hpos.comp_neg
  simp only [neg_Ioi,neg_zero,profile_even] at hneg
  refine (hpos.union hneg).integrable_of_forall_notMem_eq_zero ?_
  intro t ht
  have h : t = 0 := le_antisymm
    (le_of_not_gt fun h => ht (Or.inl h)) (le_of_not_gt fun h => ht (Or.inr h))
  simp [h,profile,logJump]

def profileMass : ℝ := ∫ t, profile t

theorem profileMass_pos : 0 < profileMass := by
  apply (integral_pos_iff_support_of_nonneg profile_nonneg profile_integrable).mpr
  have h : Ioc (0:ℝ) 1 ⊆ Function.support profile :=
    fun _ ht => (profile_pos ht).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h)
  simp

end Directions.Mantle
