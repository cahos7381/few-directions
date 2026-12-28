module

public import Directions.Rigidity.BandGapBalanceCount

/-!
# Swapping centers rules out simultaneous one-sided excess or deficiency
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

def window (γ : Measure ℝ) (v r : ℝ) := γ.real (Set.Icc (v-r) (v+r))

/-- Right side for true, left side for false. The center is included on both sides. -/
def side (γ : Measure ℝ) (v : ℝ) (b : Bool) (r : ℝ) :=
  if b then γ.real (Set.Icc v (v+r)) else γ.real (Set.Icc (v-r) v)

theorem swap_right (γ : Measure ℝ) (v w : ℝ) :
    side γ v true (2*(w-v)) = window γ w (w-v) := by
  simp only [side, window, ite_true]
  rw [show w-(w-v)=v by ring, show w+(w-v)=v+2*(w-v) by ring]

theorem swap_left (γ : Measure ℝ) (v w : ℝ) :
    side γ w false (2*(w-v)) = window γ v (w-v) := by
  simp only [side, window, Bool.false_eq_true, ite_false]
  rw [show v+(w-v)=w by ring, show v-(w-v)=w-2*(w-v) by ring]

def FastCenter (γ : Measure ℝ) (v r : ℝ) :=
  ∀ b, window γ v r < side γ v b (2*r)

def SlowCenter (γ : Measure ℝ) (v r : ℝ) :=
  ∀ b, side γ v b (2*r) < window γ v r

theorem fast_countable (γ : Measure ℝ) :
    {v | ∀ᶠ r in 𝓝[>] (0:ℝ), FastCenter γ v r}.Countable := by
  apply opposed_countable
  intro v w _ hv hw
  have h₁ := hv true
  have h₂ := hw false
  rw [swap_right] at h₁
  rw [swap_left] at h₂
  exact h₁.not_ge h₂.le

theorem slow_countable (γ : Measure ℝ) :
    {v | ∀ᶠ r in 𝓝[>] (0:ℝ), SlowCenter γ v r}.Countable := by
  apply opposed_countable
  intro v w _ hv hw
  have h₁ := hv true
  have h₂ := hw false
  rw [swap_right] at h₁
  rw [swap_left] at h₂
  exact h₁.not_ge h₂.le

end BandGap

end Directions
