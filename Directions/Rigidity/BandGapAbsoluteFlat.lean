module

public import Directions.Rigidity.BandGapProjectionNull

/-!
# Full-scale flat tangents imply the fixed two-ratio gap inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}

variable {S T : Set ℝ}


theorem flat_gap_ae_radius [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : FlatAngle γ e) : ∀ᶠ d in 𝓝[>] (0:ℝ), FlatGap γ e d := by
  have hu := (flat_window h (show (0:ℝ) < 2 by norm_num)).eventually_lt_const
    (show (2:ℝ) < 3 by norm_num)
  unfold FlatGap
  apply eventually_all.mpr
  intro i
  have hl := ((h.2 1 one_pos i).sub (h.2 (1/2) (by norm_num) i)).eventually_const_lt
    (show (3:ℝ)/16 < 1/2-1/2/2 by norm_num)
  filter_upwards [h.1,hu,hl] with d hd hu' hl'
  rw [one_mul,show (1:ℝ)/2*d=d/2 by ring,← sub_div] at hl'
  have h₁ := (div_lt_iff₀ hd).mp hu'
  have h₂ := (lt_div_iff₀ hd).mp hl'
  linarith

theorem right_dilation (h : 0 < t) (d : ℝ) :
    Tendsto (fun x => t*x) (𝓝[>] d) (𝓝[>] (t*d)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (continuous_const.mul continuous_id).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_lt_mul_of_pos_left hx h

theorem right_half (d : ℝ) :
    Tendsto (fun x => x/2) (𝓝[>] d) (𝓝[>] (d/2)) := by
  simpa only [one_div,inv_mul_eq_div] using right_dilation (show (0:ℝ) < 1/2 by norm_num) d

end BandGap

end Directions
