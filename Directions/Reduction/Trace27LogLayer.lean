module

public import Directions.Reduction.Trace27Height

/-!
# Uniformly integrable layers of anisotropic logarithmic gains
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {s b a h z M C : ℝ}

def gain (s a h : ℝ) (p : ℝ × ℝ) :=
  Real.log (1 + (h*(p.1-a)/intercept s p)^2)

theorem gain_nn (s a h : ℝ) (p : ℝ × ℝ) : 0 ≤ gain s a h p :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

theorem gain_measurable (s a h : ℝ) : Measurable (gain s a h) := by
  unfold gain intercept
  apply Real.measurable_log.comp
  fun_prop

theorem NoCenterLines.intercept_ne (ho : NoCenterLines ρ) (s : ℝ) :
    ∀ᵐ p ∂ρ, intercept s p ≠ 0 := by
  filter_upwards [ho.1,ho.2 s] with p hp hs
  intro he
  exact hs ((div_eq_iff hp).mpr (sub_eq_zero.mp he))

theorem gain_level_iff (hz : 0 < z) (hh : 0 < h) {p : ℝ × ℝ} (hp : intercept s p ≠ 0) :
    z < gain s a h p ↔ p ∈ coneAt s 0 a (logWidth z*h) := by
  have he : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
  have hv := abs_pos.mpr hp
  have hr := Real.sqrt_pos.mpr he
  change z < Real.log (1 + (h*(p.1-a)/intercept s p)^2) ↔
    |intercept s p-0| < logWidth z*h*|p.1-a|
  rw [Real.lt_log_iff_exp_lt (by positivity), ← sub_lt_iff_lt_add',
    ← Real.sqrt_lt_sqrt_iff he.le,Real.sqrt_sq_eq_abs,abs_div,abs_mul,abs_of_pos hh,
    lt_div_iff₀ hv,sub_zero,logWidth,mul_assoc,← div_eq_inv_mul,lt_div_iff₀ hr,mul_comm]

theorem gain_levels (ho : NoCenterLines ρ) (hz : 0 < z) (hh : 0 < h) (s a : ℝ) :
    ρ.real {p | z < gain s a h p} = coneMass ρ s 0 a (logWidth z*h) := by
  apply measureReal_congr
  filter_upwards [ho.intercept_ne s] with p hp
  exact gain_level_iff hz hh hp

def ConeControl (ρ : Measure (ℝ × ℝ)) (s b a C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → coneMass ρ s b a h ≤ C*h

theorem cone_control [IsFiniteMeasure ρ]
    (ht : Tendsto (fun h => h⁻¹ * coneMass ρ s b a h) (𝓝[>] 0) (𝓝 M)) :
    ∃ C : ℝ, 0 < C ∧ ConeControl ρ s b a C := by
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (eventually_le_nhds (show M < |M| + 1 by linarith [le_abs_self M])))
  change 0 < δ at hδ
  let C := max (|M|+1) (ρ.real univ / δ)
  have hc : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,hc,fun h hh => ?_⟩
  rcases lt_or_ge h δ with hu|hu
  · have hf : h⁻¹ * coneMass ρ s b a h ≤ |M|+1 := hδ' ⟨hh,hu⟩
    rw [inv_mul_eq_div] at hf
    exact (div_le_iff₀ hh).mp (hf.trans (le_max_left _ _))
  · have hv : ρ.real univ ≤ C*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    exact (measureReal_mono (subset_univ _)).trans
      (hv.trans (mul_le_mul_of_nonneg_left hu hc.le))

theorem gain_control (ho : NoCenterLines ρ) (hc : ConeControl ρ s 0 a C)
    (hh : 0 < h) (hz : 0 < z) :
    ρ.real {p | z < gain s a h p} ≤ (C*h)*logWidth z := by
  rw [gain_levels ho hz hh]
  apply (hc _ (mul_pos (logWidth_pos hz) hh)).trans_eq
  ring

theorem gain_integrable [IsFiniteMeasure ρ] (ho : NoCenterLines ρ)
    (hc : ConeControl ρ s 0 a C) (hh : 0 < h) : Integrable (gain s a h) ρ := by
  have hn : 0 ≤ᵐ[ρ] gain s a h := ae_of_all _ (gain_nn s a h)
  have hm := gain_measurable s a h
  have hu : ∫⁻ p, ENNReal.ofReal (gain s a h p) ∂ρ < ⊤ := by
    rw [lintegral_eq_lintegral_meas_lt ρ hn hm.aemeasurable]
    apply lt_of_le_of_lt _ (Integrable.const_mul logWidth_int (C*h)).lintegral_lt_top
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have ht := ENNReal.ofReal_le_ofReal (gain_control ho hc hh hz)
    rw [Measure.real,ENNReal.ofReal_toReal (by finiteness)] at ht
    exact ht
  apply (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hu.ne).congr
  exact ae_of_all _ fun p => ENNReal.toReal_ofReal (gain_nn s a h p)

end Trace
end Directions
