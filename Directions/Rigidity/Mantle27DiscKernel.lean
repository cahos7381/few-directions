module

public import Directions.Rigidity.OrchardHarmonic
public import Directions.Rigidity.Mantle27Turn
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Circle averages of the logarithmic kernel including poles on the circle
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def kernel (z w : ℂ) := log ‖z-w‖

def clipped (r : ℝ) (z w : ℂ) := log (max r ‖z-w‖)

def potential (μ : Measure ℂ) (z : ℂ) := ∫ w, kernel z w ∂μ

def BoundedMass (μ : Measure ℂ) : Prop := ∃ B : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ B

def RegularAt (μ : Measure ℂ) (z : ℂ) : Prop :=
  Integrable (kernel z) μ ∧ ∀ᵐ w ∂μ, z ≠ w

theorem kernel_symm (z w : ℂ) : kernel z w = kernel w z := by
  rw [kernel,kernel,norm_sub_rev]

theorem kernel_average (hr : 0 < r) (z w : ℂ) :
    circleAverage (fun x => kernel x w) z r = clipped r z w := by
  unfold kernel clipped
  rcases le_total ‖z-w‖ r with h|h
  · rw [max_eq_left h]
    apply circleAverage_log_norm_sub_const_of_mem_closedBall
    rwa [mem_closedBall,dist_eq_norm',abs_of_pos hr]
  rw [max_eq_right h,circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  have h₁ : 1 ≤ r⁻¹ * ‖z-w‖ := by
    rw [le_inv_mul_iff₀ hr,mul_one]
    exact h
  rw [posLog_eq_log (h₁.trans (le_abs_self _)),
    log_mul (inv_ne_zero hr.ne') (hr.trans_le h).ne',log_inv]
  ring

theorem kernel_turn (hr : 0 < r) (z w : ℂ) :
    (∫ θ, kernel (circleMap z r θ) w ∂turn) = (2*π)*clipped r z w := by
  have h := kernel_average hr z w
  rw [turn_average] at h
  rw [← h,← mul_assoc,mul_inv_cancel₀ two_pi_pos.ne',one_mul]

theorem kernel_int (hr : 0 < r) (z w : ℂ) :
    Integrable (fun θ => kernel (circleMap z r θ) w) turn :=
  turn_log_norm (g := fun x => x-w) (fun _ _ => analyticAt_id.sub analyticAt_const) hr

theorem kernel_turn_bound (hr : 0 < r) (z : ℂ) (hw : ‖w‖ ≤ B) :
    (∫ θ, ‖kernel (circleMap z r θ) w‖ ∂turn) ≤ (2*π)*(2*(‖z‖+r+B)-log r) := by
  let M := ‖z‖+r+B
  have hm : 0 ≤ M := add_nonneg (add_nonneg (norm_nonneg _) hr.le) ((norm_nonneg _).trans hw)
  have hi := kernel_int hr z w
  have hu (θ : ℝ) : kernel (circleMap z r θ) w ≤ M := by
    have he := circleMap_mem_sphere z hr.le θ
    rw [mem_sphere,dist_eq_norm] at he
    apply (log_le_self (norm_nonneg _)).trans
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ hw
    linarith only [norm_sub_norm_le (circleMap z r θ) z,he]
  have hs (θ : ℝ) :
      ‖kernel (circleMap z r θ) w‖ ≤ 2*M-kernel (circleMap z r θ) w := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hm,hu θ]
  apply (integral_mono hi.norm ((integrable_const (2*M)).sub hi) hs).trans
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const (2*M)) hi,integral_const,smul_eq_mul,turn_real,kernel_turn hr]
  have he : log r ≤ clipped r z w := log_le_log hr (le_max_left _ _)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) two_pi_pos.le

end Disc

end Directions.Mantle
