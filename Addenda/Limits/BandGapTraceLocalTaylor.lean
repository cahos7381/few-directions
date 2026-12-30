module

public import Addenda.Limits.BandGapTraceLocalInvariant

/-!
# Taylor polynomials give uniform entire approximants after rescaling
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}


/-- Uniform approximation by entire functions on a single observation square. -/
def squareApprox (h : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∈ Q 4, ‖g z - h z‖ < δ

theorem square_approx_cont (hh : squareApprox h) : ContinuousOn h (Q 4) := by
  choose g hg he using fun n => hh _ (tick_pos n)
  have hu : TendstoUniformlyOn g h atTop (Q 4) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [tick_tends.eventually (Ioc_mem_nhdsGT hδ)] with n hn z hz
    rw [dist_comm,dist_eq_norm]
    exact (he n z hz).trans_le hn.2
  exact hu.continuousOn
    (Eventually.of_forall fun n => (hg n).continuous.continuousOn).frequently

theorem partial_sum_entire (P : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    Differentiable ℂ (P.partialSum n) := by
  unfold FormalMultilinearSeries.partialSum
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
  fun_prop

theorem local_square_approx (hh : AnalyticAt ℂ h a) :
    ∃ ρ : ℝ, 0 < ρ ∧ squareApprox (fun z => h (a + ρ*z)) := by
  obtain ⟨P,r,hr⟩ := hh
  obtain ⟨b,hb,hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hp : 0 < (b : ℝ) := by simpa using hb
  let ρ := (b:ℝ)/9
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,fun δ hδ => ?_⟩
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hr.tendstoUniformlyOn hb') δ hδ).exists
  refine ⟨fun z => P.partialSum n (ρ*z),?_,fun z hz => ?_⟩
  · exact (partial_sum_entire P n).comp (show Differentiable ℂ (fun z => (ρ:ℂ)*z) by fun_prop)
  have hm : (ρ:ℂ) * z ∈ Metric.ball 0 b := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    have hq : ‖z‖ ≤ 8 := (Complex.norm_le_abs_re_add_abs_im z).trans
      (by linarith only [hz.1,hz.2])
    exact (mul_le_mul_of_nonneg_left hq hρ.le).trans_lt (by unfold ρ; linarith only [hp])
  rw [← dist_eq_norm,dist_comm]
  exact hn _ hm

end BandGap

end Directions
