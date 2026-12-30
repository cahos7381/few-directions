module

public import Addenda.Limits.BandGapTraceTilt

/-!
# Exact gradient translation and Laplacian preservation after variable-radius smoothing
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


def tracePotential (μ : Measure ℂ) (ε : ℝ) (E : Set ℂ) (c : ℂ) : ℂ → ℝ :=
  traceTilt (softPotential μ (s ε E)) c

theorem trace_potential_smooth [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) (c : ℂ) :
    ContDiff ℝ 2 (tracePotential μ ε E c) := by
  exact trace_tilt_smooth (softPotential_contDiff hk hμ
    (variable_continuous ε E) (soft_radius_pos he E)) c

theorem trace_potential_lap [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) (c : ℂ) :
    lap (tracePotential μ ε E c) = lap (softPotential μ (s ε E)) := by
  exact trace_tilt_lap (softPotential_contDiff hk hμ
    (variable_continuous ε E) (soft_radius_pos he E)) c

theorem trace_potential_positive [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) (c z : ℂ) :
    0 ≤ lap (tracePotential μ ε E c) z := by
  rw [trace_potential_lap hk hμ he]
  exact softPotential_lap_nonneg hk hμ (variable_continuous ε E) (soft_radius_pos he E) z

theorem trace_potential_gradient [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) (c z : ℂ) :
    let u := tracePotential μ ε E c
    (dx u z : ℂ) - I * (dy u z : ℂ) = softGradient μ ε E z - c := by
  have ht := variable_continuous ε E
  have hp := soft_radius_pos he E
  exact (trace_tilt_grad (softPotential_contDiff hk hμ ht hp) c z).trans
    (congrArg (· - c) (softPotential_grad hk hμ ht hp z))

theorem trace_potential_partial [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) (c z : ℂ) :
    let u := tracePotential μ ε E c
    max |dx u z| |dy u z| ≤ ‖softGradient μ ε E z - c‖ := by
  intro u
  have hd : (dx u z : ℂ) - I * (dy u z : ℂ) = softGradient μ ε E z - c :=
    trace_potential_gradient hk hμ he E c z
  rw [← hd]
  have h₁ := Complex.abs_re_le_norm ((dx u z : ℂ) - I * (dy u z : ℂ))
  have h₂ := Complex.abs_im_le_norm ((dx u z : ℂ) - I * (dy u z : ℂ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,zero_sub,abs_neg] at h₁ h₂
  exact max_le h₁ h₂

end BandGap

end Directions
