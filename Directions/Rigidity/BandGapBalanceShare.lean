module

public import Directions.Rigidity.BandGapBalanceInterpolate

/-!
# Transferring a side fraction along an arbitrary positive scale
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

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

/-- If a fraction is formed by a monotone numerator and a monotone complementary
numerator, its oscillation is bounded by the relative change of total mass. -/
def ControlledShare (m g : ℝ → ℝ) :=
  ∀ s t : ℝ, s ≤ t → 0 < m s → 0 < m t → |g s - g t| ≤ m t / m s - 1

theorem ratio_between (hscale : ∀ x, Scale m x (β*x)) (x y : ℝ) :
    Tendsto (fun r => m (Real.exp y*r) / m (Real.exp x*r)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.exp (β*y) / Real.exp (β*x))) := by
  rw [← Real.exp_sub, ← mul_sub]
  have h := hscale (y-x)
  unfold Scale at h
  refine (h.comp (radius_change (Real.exp_pos x))).congr' ?_
  exact Eventually.of_forall fun r => by
    rw [Function.comp_apply, Real.exp_sub, ← mul_assoc,
      div_mul_cancel₀ _ (Real.exp_pos x).ne']

theorem interpolate_side {D : Set ℝ} (hm : PositiveNear m) (hc : ControlledShare m g)
    (hd : Dense D) (hscale : ∀ x, Scale m x (β*x))
    (hs : ∀ x ∈ D, SameSide g x) (x : ℝ) : SameSide g x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := Real.exp_pos (β*x)
  obtain ⟨y,hy,hxy,hy'⟩ := dense_above (β:=β) (x:=x) hd
    (show Real.exp (β*x) < (1+ε/2)*Real.exp (β*x) by nlinarith)
  have ht := (ratio_between hscale x y).eventually_lt_const ((div_lt_iff₀ hp).mpr hy')
  have h₁ := Metric.tendsto_nhds.mp (hs y hy) (ε/2) (by positivity)
  filter_upwards [ht,h₁,(radius_change (Real.exp_pos x)).eventually hm,
    (radius_change (Real.exp_pos y)).eventually hm,self_mem_nhdsWithin] with r hr h₁ hx hy hpos
  have hu := hc _ _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy.le)
    (show 0 < r from hpos).le) hx hy
  rw [Real.dist_eq,sub_zero] at h₁ ⊢
  linarith [abs_sub_le (g (Real.exp x*r)) (g (Real.exp y*r)) (g r)]

theorem half_of_flip (hf : FlipSide g x) (hs : SameSide g x) :
    Tendsto g (𝓝[>] 0) (𝓝 (1/2)) := by
  unfold FlipSide at hf
  unfold SameSide at hs
  have ht := (hf.sub hs).div_const 2
  rw [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun r => by ring)

end BandGap

end Directions
