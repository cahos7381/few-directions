module

public import Addenda.Limits.BandGapTraceCompact

/-!
# Uniform comparison of the smooth gradient at x with any nearby assigned trace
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


theorem gradient_truncation_error [IsFiniteMeasure μ] (he : 0 < ε)
    (hp : p ∈ E) (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x)
    (hA : 0 ≤ A) (hR : 0 < R) (hl : lightUntil μ p A R) :
    ‖softGradient μ ε E x - truncatedCauchy μ p (2*d)‖ ≤
      48*A + 96 * μ.real Set.univ / R^2 * d := by
  have h₀ : 0 < d := hd.symm ▸ soft_scale_pos he E x
  have ha := light_tail hl hA hR (show 0 < 2*d by positivity)
  rw [← mul_le_mul_iff_right₀ h₀]
  refine (gradient_compare μ he hp hx hd).trans
    ((mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 6 by norm_num)).trans_eq ?_)
  field_simp
  ring

theorem trace_gradient_small [IsFiniteMeasure μ] (hl : uniformLight μ E)
    (ht : uniformTrace μ E f) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ x p : ℂ, p ∈ E →
      ‖x-p‖ ≤ softScale ε E x → softScale ε E x ≤ D →
      ‖softGradient μ ε E x - f p‖ < δ := by
  obtain ⟨R,hR,hr⟩ := hl (δ/192) (by positivity)
  obtain ⟨r,hr',hq⟩ := ht (δ/4) (by positivity)
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := hi.const_mul (96 * μ.real Set.univ / R^2)
  rw [mul_zero] at hu
  obtain ⟨D,hD,hD'⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 (r/2) from Ioc_mem_nhdsGT (by positivity)).and
      (hu.eventually_lt_const (show 0 < δ/4 by positivity))).exists
  refine ⟨D,hD.1,fun ε he x p hp hx hd => ?_⟩
  have h₀ := soft_scale_pos he E x
  have ha := gradient_truncation_error he hp hx rfl
    (show 0 ≤ δ/192 by positivity) hR (hr p hp)
  have hb := hq p hp (2*softScale ε E x) (by positivity) (by linarith only [hd,hD.2])
  have hc := (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 96 * μ.real Set.univ / R^2 by positivity)).trans_lt hD'
  have hh := dist_triangle (softGradient μ ε E x)
    (truncatedCauchy μ p (2*softScale ε E x)) (f p)
  simp only [dist_eq_norm] at hh
  linarith only [ha,hb,hc,hh,hδ]

end BandGap

end Directions
