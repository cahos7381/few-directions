/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.Axis
public import Lift30.Fields.LatticeRank
public import Mathlib.Tactic.LinearCombination

public import Lift30.Flows.LawOrbit

/-!
# Passing from the two one-sided empirical laws to the centered samples
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

open Directions.LatticeGap

theorem split_sum (h : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ ranks n, h i) + h 0 =
    (∑ i ∈ range (n+1), h i) + ∑ i ∈ range (n+1), h (-(i:ℤ)) := by
  exact eq_sub_iff_add_eq.mp (Average.Axis.axis_sum h n)

def ray (f : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)⁻¹ * ∑ i ∈ range (n+1), f i

theorem combine (h : ℤ → ℝ) {a : ℝ}
    (hp : Tendsto (ray (fun n => h n)) atTop (𝓝 a))
    (hm : Tendsto (ray (fun n => h (-(n:ℤ)))) atTop (𝓝 a)) :
    Tendsto (fun n => ((ranks n).card:ℝ)⁻¹ * ∑ i ∈ ranks n, h i) atTop (𝓝 a) := by
  have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have ht := ((hp.add hm).sub (hz.const_mul (h 0))).div (hz.const_sub 2)
    (by norm_num : (2:ℝ)-0 ≠ 0)
  rw [show (a+a-h 0*0)/(2-0)=a by ring] at ht
  apply ht.congr'
  filter_upwards with n
  unfold ray
  rw [ranks_card]
  push_cast
  have he : (2:ℝ)-1/((n:ℝ)+1) ≠ 0 := by
    have hh : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      linarith only [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  rw [Pi.div_apply]
  apply (div_eq_iff he).mpr
  field_simp
  linear_combination (2*(n:ℝ)+1) * (split_sum h n).symm

end Directions.BandGap.Lift.Rank
