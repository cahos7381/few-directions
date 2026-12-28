module

public import Directions.Rigidity.BandGapBalanceShare

/-!
# A common power exponent and a balanced side fraction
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

theorem powers_of_reflections (hm : PositiveNear m) (hmono : Monotone m)
    (hr : ¬ (Reflections m g).Countable) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ x, Scale m x (β*x) := by
  have hd := dense_scales hm hr
  obtain ⟨x,hx,hpos,_⟩ := hd.exists_between (show (0:ℝ) < 1 by norm_num)
  obtain ⟨⟨a,ha⟩,_⟩ := hx
  have h₁ := scale_mono hm hmono (scale_zero hm) ha hpos.le
  let β := a/x
  have hb : 0 ≤ β := div_nonneg h₁ hpos.le
  have he : β*x = a := div_mul_cancel₀ _ hpos.ne'
  refine ⟨β,hb,interpolate_scale hm hmono hd ?_⟩
  rintro y ⟨⟨b,hy⟩,_⟩
  rwa [← scale_linear hm hmono ha hy hpos hb he]

theorem balance_of_reflections (hm : PositiveNear m) (hmono : Monotone m)
    (hc : ControlledShare m g) (hr : ¬ (Reflections m g).Countable) :
    Tendsto g (𝓝[>] 0) (𝓝 (1/2)) := by
  have hn : (Reflections m g).Nonempty := by
    by_contra h
    exact hr ((Set.not_nonempty_iff_eq_empty.mp h).symm ▸ Set.countable_empty)
  obtain ⟨x,_,hx⟩ := hn
  obtain ⟨β,_,hscale⟩ := powers_of_reflections hm hmono hr
  have hs : ∀ y ∈ (↑(scaleGroup hm g) : Set ℝ), SameSide g y := fun _ hy => hy.2
  exact half_of_flip hx (interpolate_side hm hc (dense_scales hm hr) hscale hs x)

theorem scale_power_ratio (hscale : ∀ x, Scale m x (β*x)) (ht : 0 < t) :
    Tendsto (fun r => m (t*r) / m r) (𝓝[>] 0) (𝓝 (t^β)) := by
  have hh := hscale (Real.log t)
  unfold Scale at hh
  rwa [Real.exp_log ht,mul_comm β,← Real.rpow_def_of_pos ht] at hh

end BandGap

end Directions
