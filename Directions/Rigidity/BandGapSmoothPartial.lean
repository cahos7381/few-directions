module

public import Directions.Rigidity.BandGapVariableSmall
public import Directions.Rigidity.BandGapMassRegion

/-!
# Uniform real-partial bounds for potentials of compactly supported measures
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D M δ ε d : ℝ}
variable {E : Set ℂ}

variable {K : Set ℂ}


theorem variable_continuous (ε : ℝ) (E : Set ℂ) : Continuous (s ε E) := by
  exact continuous_const.max ((continuous_infDist_pt E).div_const 2)

theorem smooth_partial_bound [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (E : Set ℂ) (z : ℂ) :
    let U := softPotential μ (s ε E)
    |Wolff.dx U z| ≤ ‖softGradient μ ε E z‖ ∧
      |Wolff.dy U z| ≤ ‖softGradient μ ε E z‖ := by
  intro U
  have hd : (Wolff.dx U z : ℂ) - I * (Wolff.dy U z : ℂ) = softGradient μ ε E z :=
    softPotential_grad hk hμ (variable_continuous ε E) (soft_radius_pos he E) z
  rw [← hd]
  have h₁ := Complex.abs_re_le_norm ((Wolff.dx U z : ℂ) - I * (Wolff.dy U z : ℂ))
  have h₂ := Complex.abs_im_le_norm ((Wolff.dx U z : ℂ) - I * (Wolff.dy U z : ℂ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,zero_sub,abs_neg] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem smooth_uniform_bound [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsClosed E) (hn : E.Nonempty) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε →
      let U := softPotential μ (s ε E)
      (∀ z : ℂ, |Wolff.dx U z| ≤ M) ∧ (∀ z : ℂ, |Wolff.dy U z| ≤ M) := by
  obtain ⟨M,hM,hb⟩ := soft_uniform_bound hc hn hl hz hm
  refine ⟨M,hM,fun ε he => ?_⟩
  exact ⟨fun z => (smooth_partial_bound hk hμ he E z).1.trans (hb ε he z),
    fun z => (smooth_partial_bound hk hμ he E z).2.trans (hb ε he z)⟩

end BandGap

end Directions
