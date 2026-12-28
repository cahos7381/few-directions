module

public import Directions.Rigidity.BandGapProjectionLong

/-!
# An observer with a horizontally distant partner in a given direction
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


def lineHeight (v : ℝ) (p : ℂ) := p.im-v*p.re

def partnerRegion (K : Set ℂ) (a e u : ℝ) :=
  {p | p ∈ K ∧ ∃ q ∈ K, a ≤ |q.re-p.re| ∧
    |lineHeight e q - lineHeight e p| ≤ u * |q.re-p.re|}

theorem partner_region_mono (K : Set ℂ) (a e : ℝ) :
    Monotone (partnerRegion K a e) := by
  rintro u w huw p ⟨hp,q,hq,ha,he⟩
  exact ⟨hp,q,hq,ha,he.trans (mul_le_mul_of_nonneg_right huw (abs_nonneg _))⟩

theorem partner_exact (hp : p ∈ partnerRegion K a e 0) :
    p ∈ K ∧ ∃ q ∈ K, a ≤ |q.re-p.re| ∧ lineHeight e q = lineHeight e p := by
  obtain ⟨h₁,q,hq,ha,he⟩ := hp
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at he
  exact ⟨h₁,q,hq,ha,he⟩

theorem height_slope (hp : q.re ≠ p.re) (v : ℝ) :
    |lineHeight v q - lineHeight v p| = |slope p q - v| * |q.re-p.re| := by
  rw [← abs_mul,sub_mul,sight_slope hp,div_mul_cancel₀ _ (sub_ne_zero.mpr hp)]
  unfold lineHeight
  congr 1
  ring

theorem height_change (p q : ℂ) (v e : ℝ) :
    |lineHeight e q - lineHeight e p| ≤
      |lineHeight v q - lineHeight v p| + |v-e| * |q.re-p.re| := by
  have he : lineHeight e q - lineHeight e p =
      lineHeight v q - lineHeight v p + (v-e)*(q.re-p.re) := by
    unfold lineHeight
    ring
  rw [he,← abs_mul]
  exact abs_add_le _ _

end BandGap

end Directions
