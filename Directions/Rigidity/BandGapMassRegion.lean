module

public import Directions.Rigidity.BandGapMassLocal

/-!
# The low-gradient region itself retains the same mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


variable {S T : Set ℂ} {t u : ℝ}


variable {σ : ℂ → ℝ}


variable {K : Set ℂ}


theorem potential_lap_region [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R)
    (ht : ∀ z : ℂ, infDist z E ≤ ε → z ∈ T) :
    2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩ T, Wolff.lap (softPotential μ (s ε E)) z := by
  apply potential_lap_lower hk hμ he hE
  intro y hy z hz
  obtain ⟨hu,hv⟩ := lap_window_inclusion hb hr hy hz
  exact ⟨hu,ht z hv⟩

theorem potential_lap_small [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R)
    (ht : ∀ z : ℂ, infDist z E ≤ ε →
      ‖∫ y, softCauchy (s ε E y) (z-y) ∂μ‖ < δ) :
    let U := softPotential μ (s ε E)
    2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩
      {z | |Wolff.dx U z| < δ ∧ |Wolff.dy U z| < δ}, Wolff.lap U z := by
  intro U
  apply potential_lap_region hk hμ he hE hb hr
  intro z hz
  have hc : Continuous (s ε E) := continuous_const.max ((continuous_infDist_pt E).div_const 2)
  have hp (y : ℂ) : 0 < s ε E y := he.trans_le (le_max_left _ _)
  have h := ht z hz
  rw [← softPotential_grad hk hμ hc hp] at h
  have h₁ := (Complex.abs_re_le_norm _).trans_lt h
  have h₂ := (Complex.abs_im_le_norm _).trans_lt h
  simp only [Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,zero_sub,abs_neg] at h₁ h₂
  exact ⟨h₁,h₂⟩

end BandGap

end Directions
