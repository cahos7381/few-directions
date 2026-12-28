module

public import Directions.Rigidity.BandGapVariableLocal

/-!
# A single global bound for every positive smoothing parameter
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


theorem gradient_bound_radius [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hR : 0 < R) (hl : ∀ p ∈ E, lightUntil μ p 1 R) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z)
    (he : 0 < ε) (x : ℂ) :
    ‖softGradient μ ε E x‖ ≤ 54 + 26 * μ.real Set.univ / R := by
  have hd := soft_scale_pos he E x
  rcases le_total (4 * softScale ε E x) R with hh|hh
  · apply (gradient_near hc hn he zero_le_one hh hl hz hm).trans
    rw [mul_one]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left (show softScale ε E x ≤ R/4 by linarith)
      (by positivity : 0 ≤ 104 * μ.real Set.univ / R^2)).trans_eq ?_
    field_simp
    ring
  · apply (gradient_total μ he E x).trans
    refine le_add_of_nonneg_of_le (by norm_num) ?_
    rw [div_mul_eq_mul_div]
    rw [div_le_div_iff₀ hd hR]
    have hb := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 6 * μ.real Set.univ by positivity)
    linarith [show 0 ≤ μ.real Set.univ * softScale ε E x by positivity]

theorem soft_uniform_bound [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ x : ℂ, ‖softGradient μ ε E x‖ ≤ B := by
  obtain ⟨R,hR,hr⟩ := hl 1 one_pos
  exact ⟨54 + 26 * μ.real Set.univ / R,by positivity,
    fun _ he x => gradient_bound_radius hc hn hR hr hz hm he x⟩

end BandGap

end Directions
