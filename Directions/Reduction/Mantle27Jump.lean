module

public import Directions.Reduction.Mantle27Window
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Uniform integral control of absolute logarithmic jumps
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Negative logarithmic spike, extended by zero outside the unit interval. -/
def logSpike (t : ℝ) : ℝ := max 0 (-Real.log t)

theorem logSpike_nonneg (t : ℝ) : 0 ≤ logSpike t := le_max_left ..

theorem window_nonpos_log {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) : Real.log s ≤ 0 := by
  rw [← Real.log_abs]
  exact Real.log_nonpos (abs_nonneg _) (abs_le.mpr hs)

theorem logSpike_integrable : Integrable logSpike := by
  have h : Integrable Real.log window := by simpa using window_log 0
  have hi : IntegrableOn logSpike (Icc (-1:ℝ) 1) := by
    apply h.neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (max_eq_right (neg_nonneg.mpr (window_nonpos_log ht))).symm
  apply hi.integrable_of_forall_notMem_eq_zero
  intro t ht
  have h' : 1 < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
  have h₀ := Real.log_nonneg h'.le
  rw [Real.log_abs] at h₀
  exact max_eq_left (neg_nonpos.mpr h₀)

theorem logSpike_shift (z : ℝ) :
    (∫ s, logSpike (s+z) ∂window) ≤ ∫ s, logSpike s := by
  rw [← integral_add_right_eq_self logSpike z]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => logSpike_nonneg _) (logSpike_integrable.comp_add_right z)

theorem window_abs_increment {x h : ℝ} (hx : x ≠ 0) :
    (∫ s, ‖Real.log (x+h/s) - Real.log x‖ ∂window) ≤
    profile (x/h) + 2 * ∫ s, logSpike s := by
  let F := fun s => Real.log (x+h/s) - Real.log x
  have hi : Integrable F window := window_log_increment hx
  have hj := ((logSpike_integrable.comp_add_right (h/x)).mono_measure
    (show window ≤ volume from Measure.restrict_le_self)).const_mul 2
  calc
    _ ≤ ∫ s, F s + 2 * logSpike (s+h/x) ∂window := by
      apply integral_mono_ae hi.norm (hi.add hj)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        window_log_shift_ae (h := h) hx] with s hs h₁
      change ‖Real.log (x+h/s) - Real.log x‖ ≤
        Real.log (x+h/s) - Real.log x + 2 * logSpike (s+h/x)
      rw [Real.norm_eq_abs,h₁]
      have hl := window_nonpos_log hs
      have hh : -Real.log (s+h/x) ≤ logSpike (s+h/x) := le_max_right ..
      exact abs_le.mpr ⟨by linarith only [hl,hh],
        by linarith only [logSpike_nonneg (s+h/x)]⟩
    _ = profile (x/h) + 2 * ∫ s, logSpike (s+h/x) ∂window := by
      rw [integral_add hi hj,integral_const_mul]
      exact congrArg (fun r => r + 2 * ∫ s, logSpike (s+h/x) ∂window)
        (window_log_identity hx)
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left (logSpike_shift _) zero_le_two) _

theorem avoid_diagonal (μ : Measure ℝ) [SFinite μ] : ∀ᵐ x : ℝ, ∀ᵐ y ∂μ, x-y ≠ 0 := by
  have h : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, p.2-p.1 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const).compl).mpr
    apply ae_of_all
    intro x
    filter_upwards [avoid_singleton x] with y hy
    exact sub_ne_zero.mpr hy
  have h' : ∀ᵐ p : ℝ × ℝ ∂volume.prod μ, p.1-p.2 ≠ 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

end Directions.Mantle
