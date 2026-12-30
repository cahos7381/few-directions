/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildReach

/-!
# No gap between unequal velocities collapses after anchoring
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v τ : ℤ → ℝ} {i j k l e : ℤ} {X U t : Clock}

def anchored (X : Clock) (i k : ℤ) (l : ℤ) : ℝ := limsup (rel X i k l) atTop

def scaled (X : Clock) (i k : ℤ) (Z : Clock) : Clock :=
  fun n l => (Z n l-Z n i)/(X n k-X n i)

def OppositeOrder (v x : ℤ → ℝ) : Prop := ∀ ⦃i k⦄, v i < v k → x k < x i

namespace Realization
variable (h : Realization d v τ t X U e)
include h

theorem anchored_limit (hik : v i ≠ v k) (l : ℤ) :
    Tendsto (fun n => scaled X i k X n l) atTop (𝓝 (anchored X i k l)) := by
  obtain ⟨r,hr⟩ := h.known hik l
  unfold anchored
  rw [hr.limsup_eq]
  exact hr

theorem anchored_gap (hik : v i ≠ v k) (j l : ℤ) :
    Tendsto (fun n => (X n j-X n l)/(X n k-X n i)) atTop
      (𝓝 (anchored X i k j-anchored X i k l)) := by
  apply ((h.anchored_limit hik j).sub (h.anchored_limit hik l)).congr'
  filter_upwards with n
  simp only [scaled,← sub_div,sub_sub_sub_cancel_right]

theorem reciprocal (hik : v i ≠ v k) (hlj : v l ≠ v j) :
    (anchored X i k j-anchored X i k l) * (anchored X l j k-anchored X l j i) = 1 := by
  apply tendsto_nhds_unique ((h.anchored_gap hik j l).mul (h.anchored_gap hlj k i))
  apply tendsto_const_nhds.congr'
  filter_upwards [h.order.apart hik.symm,h.order.apart hlj.symm] with n hk hj
  rw [div_mul_div_cancel₀ hk,div_self hj]

theorem opposite (hik : v k < v i) : OppositeOrder v (anchored X i k) := by
  intro a b hab
  have hn : 0 ≠ anchored X i k a-anchored X i k b :=
    (left_ne_zero_of_mul_eq_one (h.reciprocal hik.ne' hab.ne')).symm
  apply sub_pos.mp
  apply lt_of_le_of_ne _ hn
  apply ge_of_tendsto (h.anchored_gap hik.ne' a b)
  filter_upwards [h.order hik,h.order hab] with n hi ha
  exact (div_pos (sub_pos.mpr ha) (sub_pos.mpr hi)).le

theorem scaled_realizes (i k : ℤ) :
    Realizes d v t (scaled X i k X) (scaled X i k U) := by
  intro a b hab
  filter_upwards [h.equation a b hab] with n hn
  simp only [scaled,← sub_div,sub_sub_sub_cancel_right,hn,div_mul_eq_mul_div]

end Realization

end Directions.BandGap.Lift.Rank.Wild
