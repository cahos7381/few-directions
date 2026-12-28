module

public import Directions.Rigidity.BandGapBalanceFlat
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Positive radius scaling and changes of the right-side mass fraction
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

/-- A positive mass function near the origin. -/
def PositiveNear (m : ℝ → ℝ) := ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < m r

/-- Logarithmic parameters make composition of radius changes additive. -/
def Scale (m : ℝ → ℝ) (x a : ℝ) :=
  Tendsto (fun r => m (Real.exp x*r) / m r) (𝓝[>] 0) (𝓝 (Real.exp a))

def SameSide (g : ℝ → ℝ) (x : ℝ) :=
  Tendsto (fun r => g (Real.exp x*r) - g r) (𝓝[>] 0) (𝓝 0)

def FlipSide (g : ℝ → ℝ) (x : ℝ) :=
  Tendsto (fun r => g (Real.exp x*r) + g r) (𝓝[>] 0) (𝓝 1)

theorem radius_change (hs : 0 < s) :
    Tendsto (fun r => s*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul s
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos hs hr

theorem scale_zero (hm : PositiveNear m) : Scale m 0 0 := by
  unfold Scale
  rw [Real.exp_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm] with r hr
  rw [one_mul, div_self hr.ne']

theorem scale_add (hm : PositiveNear m) (hx : Scale m x a) (hy : Scale m y b) :
    Scale m (x+y) (a+b) := by
  unfold Scale at *
  rw [Real.exp_add a b]
  refine ((hx.comp (radius_change (Real.exp_pos y))).mul hy).congr' ?_
  filter_upwards [(radius_change (Real.exp_pos y)).eventually hm] with r hr
  simp only [Function.comp_apply, Real.exp_add, mul_assoc]
  rw [div_mul_div_cancel₀ hr.ne']

theorem scale_neg (hx : Scale m x a) :
    Scale m (-x) (-a) := by
  unfold Scale at *
  rw [Real.exp_neg a]
  refine ((hx.comp (radius_change (Real.exp_pos (-x)))).inv₀
    (Real.exp_pos _).ne').congr' ?_
  apply Eventually.of_forall
  intro r
  simp only [Function.comp_apply, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos x).ne',
    inv_div]

end BandGap

end Directions
