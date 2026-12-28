module

public import Directions.Rigidity.BandGapVariableIntegral

/-!
# A uniform near-set gradient bound with an explicit vanishing error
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


theorem gradient_density [IsFiniteMeasure μ] (he : 0 < ε) (hp : p ∈ E)
    (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x)
    (hA : 0 ≤ A) (hR : 4*d ≤ R) (hl : lightUntil μ p A R)
    (hz : ∀ z : ℂ, LogRegular μ z) (hmin : ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ‖softGradient μ ε E x‖ ≤ 54*A + (104 * μ.real Set.univ / R^2) * d := by
  have h₀ : 0 < d := hd.symm ▸ soft_scale_pos he E x
  have h₁ : 0 < 2*d := by positivity
  have h₂ : 0 < R := by linarith
  have ha := light_tail hl hA h₂ h₁
  have hb := cauchy_density_bound h₁ (by linarith : 2*(2*d) ≤ R) hA hl hz hmin
  refine (gradient_scale μ he hp hx hd).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 6)) h₀.le) hb).trans_eq ?_
  field_simp
  ring

theorem gradient_near [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (he : 0 < ε) (hA : 0 ≤ A) (hR : 4 * softScale ε E x ≤ R)
    (hl : ∀ p ∈ E, lightUntil μ p A R) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ‖softGradient μ ε E x‖ ≤
      54*A + (104 * μ.real Set.univ / R^2) * softScale ε E x := by
  obtain ⟨p,hp,hd⟩ := hc.exists_infDist_eq_dist hn x
  rw [dist_eq_norm] at hd
  exact gradient_density he hp (hd.ge.trans (le_max_right _ _)) rfl hA hR (hl p hp) hz (hm p hp)

end BandGap

end Directions
