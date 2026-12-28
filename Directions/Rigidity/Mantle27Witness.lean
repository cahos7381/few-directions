module

public import Directions.Rigidity.Mantle27Turn
public import Directions.Rigidity.Mantle27Upper

/-!
# One sequence of holomorphic witnesses at a nonreal point
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Complex Real MeromorphicOn
open scoped ComplexConjugate

variable {c z w : ℂ} {R : ℝ} {g : ℂ → ℂ}

def arcWeight (c w : ℂ) (R θ : ℝ) := poissonKernel c w (circleMap c R θ)

def arcScore (c : ℂ) (R a : ℝ) (g : ℂ → ℂ) (θ : ℝ) :=
  a * Real.log ‖g (circleMap c R θ)‖

/-- Only the upper estimate needs to be coherent around the circle. The
maximizing determinant at the chosen center may depend on the center. -/
structure Witness (c w : ℂ) (R : ℝ) (a : ℕ → ℝ) (g : ℕ → ℂ → ℂ)
    (B H : ℝ → ℝ) (A : ℝ) : Prop where
  bound : Integrable B turn
  valid : ∀ᶠ n in atTop, 0 ≤ a n ∧ AnalyticOnNhd ℂ (g n) (closedBall c R) ∧
    g n w ≠ 0 ∧ ∀ᵐ θ ∂turn, g n (circleMap c R θ) ≠ 0 →
      arcScore c R (a n) (g n) θ ≤ B θ
  upper : ∀ᵐ θ ∂turn, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    g n (circleMap c R θ) ≠ 0 → arcScore c R (a n) (g n) θ ≤ H θ + ε
  value : Tendsto (fun n => a n * Real.log ‖g n w‖) atTop (𝓝 A)

variable {a : ℕ → ℝ} {f : ℕ → ℂ → ℂ} {B H : ℝ → ℝ} {A : ℝ}

theorem turn_weight (hr : 0 < R) (hw : ‖w-c‖ ≤ R/2) (θ : ℝ) :
    0 ≤ arcWeight c w R θ ∧ arcWeight c w R θ ≤ 4 :=
  poisson_bounds (circleMap_mem_sphere c hr.le θ) hw hr

theorem turn_product_int (hr : 0 < R) (hw : ‖w-c‖ ≤ R/2) (hi : Integrable H turn) :
    Integrable (fun θ => arcWeight c w R θ * H θ) turn := by
  apply hi.bdd_mul (turn_poisson_measurable c w R).aestronglyMeasurable (c := 4)
  refine ae_of_all _ (fun θ => ?_)
  have h := turn_weight hr hw θ
  change ‖arcWeight c w R θ‖ ≤ 4
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem half_interior (hr : 0 < R) (hw : ‖w-c‖ ≤ R/2) : w ∈ ball c R :=
  mem_ball_iff_norm.mpr (hw.trans_lt (half_lt_self hr))

theorem weighted_jensen {a : ℝ} (ha : 0 ≤ a) (hr : 0 < R)
    (hw : ‖w-c‖ ≤ R/2) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hn : g w ≠ 0) :
    2*π*(a*Real.log ‖g w‖) ≤ ∫ θ, arcWeight c w R θ * arcScore c R a g θ ∂turn := by
  have h := jensen_point hg (half_interior hr hw) hn
  rw [turn_average] at h
  have he := (le_inv_mul_iff₀ two_pi_pos).mp h
  have ht := mul_le_mul_of_nonneg_left he ha
  rw [mul_left_comm a,← integral_const_mul] at ht
  apply ht.trans_eq
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change a * (arcWeight c w R θ * Real.log ‖g (circleMap c R θ)‖) =
    arcWeight c w R θ * arcScore c R a g θ
  rw [arcScore]
  ring

theorem Witness.limit (h : Witness c w R a f B H A)
    (hr : 0 < R) (hw : ‖w-c‖ ≤ R/2) (hi : Integrable H turn) :
    2*π*A ≤ ∫ θ, arcWeight c w R θ * H θ ∂turn := by
  have hu : ∀ᵐ θ ∂turn, ∀ᶠ n in atTop, f n (circleMap c R θ) ≠ 0 := by
    have h₀ : ∀ᵐ θ ∂turn, ∀ n, AnalyticOnNhd ℂ (f n) (closedBall c R) →
        f n w ≠ 0 → f n (circleMap c R θ) ≠ 0 :=
      ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hg =>
        ae_all_iff.mpr fun hn => turn_nonzero hg (half_interior hr hw) hn
    exact h₀.mono fun _ hθ => h.valid.mono fun n hn => hθ n hn.2.1 hn.2.2.1
  refine integrated_upper (f := fun n θ => arcWeight c w R θ * arcScore c R (a n) (f n) θ)
    (turn_product_int hr hw h.bound) (turn_product_int hr hw hi)
    (h.value.const_mul (2*π)) ?_ ?_
  · filter_upwards [h.valid] with n hn
    obtain ⟨ha,hg,hz,hb⟩ := hn
    refine ⟨turn_product_int hr hw ((turn_log_norm hg hr).const_mul (a n)),?_,
      weighted_jensen ha hr hw hg hz⟩
    filter_upwards [hb,turn_nonzero hg (half_interior hr hw) hz] with θ hh hz'
    exact mul_le_mul_of_nonneg_left (hh hz') (turn_weight hr hw θ).1
  filter_upwards [h.upper,hu] with θ hθ hne ε he
  filter_upwards [hθ (ε/4) (by positivity),hne] with n hh hn
  have h₀ := turn_weight hr hw θ
  apply (mul_le_mul_of_nonneg_left (hh hn) h₀.1).trans
  nlinarith only [h₀.2,he]

end Directions.Mantle
