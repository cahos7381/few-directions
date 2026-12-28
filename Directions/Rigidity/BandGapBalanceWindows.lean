module

public import Directions.Rigidity.BandGapBalancePower

/-!
# Symmetric windows are the sum of their two monotone sides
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

theorem window_mono (γ : Measure ℝ) [IsFiniteMeasure γ] (v : ℝ) :
    Monotone (window γ v) := by
  intro r s hrs
  exact measureReal_mono (Set.Icc_subset_Icc (by linarith) (by linarith))

theorem side_mono (γ : Measure ℝ) [IsFiniteMeasure γ] (v : ℝ) (b : Bool) :
    Monotone (side γ v b) := by
  intro r s hrs
  cases b <;> simp only [side, Bool.false_eq_true,ite_false,ite_true] <;>
    exact measureReal_mono (Set.Icc_subset_Icc (by linarith) (by linarith))

theorem window_split (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (v r : ℝ) : window γ v r = side γ v true r + side γ v false r := by
  simp only [window,side,Bool.false_eq_true,ite_false,ite_true]
  by_cases h : 0 ≤ r
  · have h₁ : v-r ≤ v := by linarith
    have h₂ : v ≤ v+r := by linarith
    rw [← Set.Icc_union_Icc_eq_Icc h₁ h₂, add_comm (γ.real _) (γ.real _)]
    refine measureReal_union₀ measurableSet_Icc.nullMeasurableSet ?_
    change γ (Set.Icc (v-r) v ∩ Set.Icc v (v+r)) = 0
    rw [Set.Icc_inter_Icc, sup_eq_right.mpr h₁, inf_eq_left.mpr h₂,
      Set.Icc_self, measure_singleton]
  have h₀ : v+r < v-r := by linarith
  have h₁ : v+r < v := by linarith
  have h₂ : v < v-r := by linarith
  simp [Set.Icc_eq_empty_of_lt h₀, Set.Icc_eq_empty_of_lt h₁, Set.Icc_eq_empty_of_lt h₂]

def share (γ : Measure ℝ) (v : ℝ) (r : ℝ) := side γ v true r / window γ v r

theorem side_nonnegative (γ : Measure ℝ) (v r : ℝ) (b : Bool) : 0 ≤ side γ v b r := by
  cases b <;> exact measureReal_nonneg

end BandGap

end Directions
