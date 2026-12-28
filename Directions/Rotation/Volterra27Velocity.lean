module

public import Directions.Rotation.Volterra27Translate

/-!
# An admissible velocity from an arbitrary realized trace
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {γ : Measure ℝ} {L c : ℝ} {a : NNReal}

theorem distance_cont [IsFiniteMeasure γ] (hi : Integrable (fun z : ℝ => z) γ) :
    Continuous (value γ) := by
  apply LipschitzWith.continuous (K := ⟨mass γ, mass_pos _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  change - (mass γ * |x-y|) ≤ _ ∧ _ ≤ mass γ * |x-y|
  have h := potential_shift hi y x
  rw [abs_sub_comm] at h
  exact ⟨by linarith only [h],by linarith only [potential_shift hi x y]⟩

theorem distance_pos [IsFiniteMeasure γ] [NullSingletonClass γ] (hm : 0 < mass γ)
    (hi : Integrable (fun z : ℝ => z) γ) (x : ℝ) : 0 < value γ x := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    simp [mass] at hm
  have : NeZero γ := ⟨hγ⟩
  have hi' : Integrable (fun u : ℝ => |x-u|) γ := ((integrable_const x).sub hi).abs
  have hx : ∀ᵐ u ∂γ, u ≠ x := by
    simpa only [ae_iff,not_not,ofPred_eq_eq_singleton] using (measure_singleton (μ := γ) x)
  refine (value_nonneg γ x).lt_of_ne ?_
  intro h₀
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all γ fun u => abs_nonneg (x-u)) hi').mp h₀.symm
  obtain ⟨u,hu,hu'⟩ := (hx.and he).exists
  exact hu (sub_eq_zero.mp (abs_eq_zero.mp hu')).symm

theorem distance_minimum [IsFiniteMeasure γ] (hm : 0 < mass γ)
    (hi : Integrable (fun z : ℝ => z) γ) : ∃ c, ∀ x, value γ c ≤ value γ x := by
  let R := (value γ 0 + |first γ|) / mass γ
  have hr : 0 ≤ R := div_nonneg (add_nonneg (value_nonneg _ _) (abs_nonneg _)) hm.le
  have hz : (0:ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hr, hr⟩
  obtain ⟨c,hc,h⟩ := isCompact_Icc.exists_isMinOn ⟨0,hz⟩ (distance_cont hi).continuousOn
  refine ⟨c,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact h hx
  refine (h hz).trans ?_
  have h₁ : R < |x| := lt_of_not_ge (fun he => hx (abs_le.mp he))
  have h₂ := (div_lt_iff₀' hm).mp h₁
  have h₃ : |mass γ*x| ≤ |mass γ*x-first γ| + |first γ| := by
    simpa only [sub_add_cancel] using abs_add_le (mass γ*x-first γ) (first γ)
  rw [abs_mul,abs_of_pos hm] at h₃
  linarith only [h₂,h₃,value_jensen hi x]

theorem at_minimum [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hm : 0 < mass γ)
    (hc : ∀ x, value γ c ≤ value γ x) (ht : IntervalTests L γ) :
    (69880/45961) * value γ c ≤ L := by
  have : NullSingletonClass (translated c γ) := push_null one_pos
  have hd : 0 < radius (translated c γ) := by
    rw [translated_radius]
    exact distance_pos hm hi c
  have h := interval_bound hd (translated_minimum hi hc) (translated_tests ht c)
  rwa [translated_radius] at h

theorem at_multiple [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hm : 0 < mass γ)
    (hc : ∀ x, value γ c ≤ value γ x) (ha : 1 ≤ (a:ℝ)) (ht : IntervalTests L (a • γ)) :
    (69880/45961) * value γ c ≤ L := by
  have : NullSingletonClass (a • γ) := atomless_smul a
  have hi' : Integrable (fun z : ℝ => z) (a • γ) := hi.smul_measure_nnreal
  have hm' : 0 < mass (a • γ) := by
    rw [mass,measureReal_nnreal_smul_apply]
    exact mul_pos (lt_of_lt_of_le one_pos ha) hm
  have he (x : ℝ) : value (a • γ) x = a * value γ x := by
    rw [value,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
    rfl
  have hc' (x : ℝ) : value (a • γ) c ≤ value (a • γ) x := by
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hc x) a.coe_nonneg
  have h := at_minimum hi' hm' hc' ht
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (value_nonneg _ _) ha)
    (by norm_num : (0:ℝ) ≤ 69880/45961)).trans h

end Directions.Volterra
