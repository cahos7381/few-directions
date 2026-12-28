module

public import Directions.Rigidity.BandGapSightFactor

/-!
# Signed interval inclusions at two observers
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


def halfInterval (v : ℝ) (i : Bool) (r : ℝ) : Set ℝ :=
  if i then Set.Icc v (v+r) else Set.Icc (v-r) v

theorem half_interval_measurable (v : ℝ) (i : Bool) (r : ℝ) :
    MeasurableSet (halfInterval v i r) := by
  cases i <;> exact measurableSet_Icc

theorem side_eq (γ : Measure ℝ) (v : ℝ) (i : Bool) (r : ℝ) :
    side γ v i r = γ.real (halfInterval v i r) := by
  cases i <;> rfl

def sideGap (v : ℝ) (i : Bool) (x : ℝ) := if i then x-v else v-x

theorem half_iff (v r x : ℝ) (i : Bool) :
    x ∈ halfInterval v i r ↔ 0 ≤ sideGap v i x ∧ sideGap v i x ≤ r := by
  cases i <;> simp only [halfInterval,sideGap,Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc]
    <;> constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem reverse_gap (hne : p.re ≠ q.re) (hv : slope p q = v)
    (hx : 0 < sightFactor p q z.re) (i : Bool) :
    sideGap v (!i) (slope q z) = sightFactor p q z.re * sideGap v i (slope p z) := by
  have he := reverse_slope hne hv hx
  cases i <;> simp only [sideGap,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true] <;> linarith

theorem reverse_half (hne : p.re ≠ q.re) (hv : slope p q = v) (hl : 0 < l)
    (h₁ : l < sightFactor p q z.re) (h₂ : sightFactor p q z.re < h)
    (i : Bool) (hr : 0 < r) :
    (slope q z ∈ halfInterval v (!i) (l*r) → slope p z ∈ halfInterval v i r) ∧
    (slope p z ∈ halfInterval v i r → slope q z ∈ halfInterval v (!i) (h*r)) := by
  have hp := hl.trans h₁
  rw [half_iff,half_iff,half_iff,reverse_gap hne hv hp]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨nonneg_of_mul_nonneg_right ha hp,
      le_of_mul_le_mul_left (hb.trans (mul_le_mul_of_nonneg_right h₁.le hr.le)) hp⟩
  rintro ⟨ha,hb⟩
  exact ⟨mul_nonneg hp.le ha,mul_le_mul h₂.le hb ha (hp.trans h₂).le⟩

end BandGap

end Directions
