module

public import Directions.Rigidity.BandGapSightNear

/-!
# A finite angular density and negligible strips force zero linear point density
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


def FiniteAngleDensity (γ : Measure ℝ) (v : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), window γ v s ≤ C*s

def ZeroLineDensity (μ : Measure ℂ) (p : ℂ) :=
  Tendsto (fun r => μ.real (Metric.closedBall p r)/r) (𝓝[>] 0) (𝓝 0)

theorem ball_in_strip (p : ℂ) (v : ℝ) (hr : 0 < r) (hu : r ≤ u) :
    Metric.closedBall p r ⊆ nearStrip p v u ((1+|v|)*r) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have h₁ : |z.re-p.re| ≤ r := (Complex.abs_re_le_norm (z-p)).trans hz
  have h₂ : |z.im-p.im| ≤ r := (Complex.abs_im_le_norm (z-p)).trans hz
  refine ⟨h₁.trans hu,?_⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg v),abs_nonneg v]

theorem zero_line_density [IsFiniteMeasure μ]
    (hn : NearNegligible μ γ v p) (hd : FiniteAngleDensity γ v) :
    ZeroLineDensity μ p := by
  obtain ⟨C,hC,hc⟩ := hd
  let t := 1+|v|
  have ht : 0 < t := by positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/(2*(C*t))
  have hη : 0 < η := by positivity
  obtain ⟨u,hu,hs⟩ := hn η hη
  filter_upwards [(radius_change ht).eventually (hs.and hc),
    self_mem_nhdsWithin,(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds]
    with r hr hpos hr'
  have hpos' : 0 < r := hpos
  have h₁ := (measureReal_mono (μ:=μ) (ball_in_strip p v hpos' hr'.le)).trans hr.1
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hr.2 hη.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg measureReal_nonneg hpos'.le)]
  apply (div_lt_iff₀ hpos').mpr
  refine h₂.trans_lt ?_
  rw [show η*(C*(t*r)) = ε*r/2 by dsimp [η]; field_simp]
  exact half_lt_self (mul_pos he hpos')

end BandGap

end Directions
