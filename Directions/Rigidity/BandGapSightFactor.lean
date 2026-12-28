module

public import Directions.Rigidity.BandGapCompareFloor

/-!
# Two collinear observers see opposite deviations from the common slope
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


/-- The magnitude of the reversed change for a target horizontally between
the two observers. The expression is used only where it is positive. -/
def sightFactor (p q : ℂ) (x : ℝ) := (x-p.re)/(q.re-x)

theorem sight_factor_ne (hp : 0 < sightFactor p q x) :
    x ≠ p.re ∧ x ≠ q.re := by
  constructor <;> intro he <;> simp [sightFactor,he] at hp

theorem sight_factor_continuous (hp : 0 < sightFactor p q x) :
    ContinuousAt (sightFactor p q) x :=
  (continuousAt_id.sub continuousAt_const).div (continuousAt_const.sub continuousAt_id)
    (sub_ne_zero.mpr (sight_factor_ne hp).2.symm)

theorem sight_factor_injective (hne : p.re ≠ q.re)
    (hx : 0 < sightFactor p q x) (hy : 0 < sightFactor p q y)
    (he : sightFactor p q x = sightFactor p q y) : x = y := by
  have h₁ := sub_ne_zero.mpr (sight_factor_ne hx).2.symm
  have h₂ := sub_ne_zero.mpr (sight_factor_ne hy).2.symm
  rw [sightFactor,sightFactor,div_eq_div_iff h₁ h₂] at he
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (x-y)*(p.re-q.re)=0 by linarith)).resolve_right
    (sub_ne_zero.mpr hne)

theorem sight_slope (hp : z.re ≠ p.re) :
    slope p z = (z.im-p.im)/(z.re-p.re) :=
  chart_slope (show (z-p).re ≠ 0 from sub_ne_zero.mpr hp)

theorem reverse_slope (hne : p.re ≠ q.re) (hv : slope p q = v)
    (hx : 0 < sightFactor p q z.re) :
    slope q z - v = -sightFactor p q z.re * (slope p z - v) := by
  obtain ⟨h₁,h₂⟩ := sight_factor_ne hx
  rw [sight_slope hne.symm,div_eq_iff (sub_ne_zero.mpr hne.symm)] at hv
  rw [sight_slope h₂,sight_slope h₁,sightFactor,← neg_sub z.re q.re]
  field_simp
  linarith

end BandGap

end Directions
