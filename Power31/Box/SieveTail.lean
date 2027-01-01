/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! The real zeta series and a telescoping estimate valid in all dimensions at least two. -/

variable {d n m : ℕ}

def boxWeight (d j : ℕ) := 1 / ((j:ℝ)+1)^d

/-- The usual positive real defining series of ζ(d), indexed from zero. -/
def boxZeta (d : ℕ) := ∑' j, boxWeight d j

theorem box_summable (hd : 2 ≤ d) : Summable (boxWeight d) := by
  have hh : Summable (fun n : ℕ => 1 / (n:ℝ)^d) := Real.summable_one_div_nat_pow.mpr hd
  unfold boxWeight
  simpa using (summable_nat_add_iff 1).mpr hh

theorem boxZeta_pos (hd : 2 ≤ d) : 0 < boxZeta d := by
  have hh := (box_summable hd).sum_le_tsum ({0} : Finset ℕ)
    (fun i _ => by unfold boxWeight;positivity)
  have h₁ : 1 ≤ boxZeta d := by simpa [boxZeta,boxWeight] using hh
  exact zero_lt_one.trans_le h₁

theorem box_tail_step (hd : 2 ≤ d) (hn : 0 < n) :
    boxWeight d n + 1/((n:ℝ)+1)^(d-1) ≤ 1/(n:ℝ)^(d-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : ((n:ℝ)+1) ^ k ≥ (n:ℝ) ^ k :=
    pow_le_pow_left₀ hp.le (by linarith) _
  unfold boxWeight
  rw [show k+2-1=k+1 by omega,pow_add,pow_succ ((n:ℝ)+1) k,pow_succ (n:ℝ) k]
  calc
    _ ≤ 1 / (((n:ℝ)+1)^k*n) := by
      field_simp
      nlinarith
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem box_tail (hd : 2 ≤ d) (hn : 0 < n) :
    boxZeta d ≤ (∑ j ∈ range n, boxWeight d j) + 1/(n:ℝ)^(d-1) := by
  have hh (m : ℕ) (hm : n ≤ m) :
      (∑ j ∈ range m, boxWeight d j) + 1/(m:ℝ)^(d-1) ≤
      (∑ j ∈ range n, boxWeight d j) + 1/(n:ℝ)^(d-1) := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m h ih =>
      rw [sum_range_succ,add_assoc,Nat.cast_succ]
      exact (add_le_add_right (box_tail_step hd (hn.trans_le h)) _).trans ih
  apply le_of_tendsto (box_summable hd).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop n] with m hm
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hh m hm)

theorem boxZeta_le_two (hd : 2 ≤ d) : boxZeta d ≤ 2 := by
  have h := box_tail hd (n:=1) (by decide)
  norm_num [boxWeight] at h
  exact h

end Directions.BandGap.Lift.Box
