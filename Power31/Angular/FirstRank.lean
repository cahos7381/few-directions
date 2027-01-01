/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.AnchorTransfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Side

theorem first_bias (R : Side) {a n : ℕ} (hn : 0 < n) :
    1 - R.degree a n (R.x a)/n ≤ n*R.discrepancy a n := by
  have he : hits (face R.x (R.x a)) a 1 = 1 := by
    have hh : bar a 1 = {a} := by ext i;simp only [mem_bar,mem_singleton];omega
    rw [hits_as_sum,hh]
    simp [face]
  have ht := R.error_le_defect a n 0 (R.x a) (b:=0) (by simp)
  rw [show discount 0 = 1 by norm_num [discount],one_mul,R.flag_zero] at ht
  have hh := ((le_abs_self _).trans (bias_le (face R.x (R.x a)) a
    (show 1 ≤ n from hn))).trans ht
  rw [bias,he,Nat.cast_one,one_div,inv_mul_eq_div] at hh
  refine hh.trans ?_
  rw [←R.defect_sum a n hn]
  exact single_le_sum (fun x _ => R.defect_nonneg a n x) (R.mem a)

end Side

namespace Table
variable {T : Table} {a n : ℕ}

/-- The ranks are individual edges. In particular the first edge is
the only common rank of its row and column in the sample. -/
theorem first_intersection (T : Table) (hv : a+n ≤ T.M) (hn : 0 < n) :
    T.rows.degree a n (T.x a) + T.cols.degree a n (T.y a) ≤ (n:ℝ)+1 := by
  let P := fun i => T.x i = T.x a
  let Q := fun i => T.y i = T.y a
  have ha : a ∈ range T.M := mem_range.mpr (by omega)
  have hh : hits (fun i => P i ∧ Q i) a n ≤ 1 := by
    refine le_trans (hits_imp (Q:=fun i => i = a) ?_) ?_
    · intro i hi h
      exact T.unique (bar_sub hv hi) ha h.1 h.2
    unfold hits
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter] at hi hj
    exact hi.2.trans hj.2.symm
  have hp : hits (fun i => P i ∧ ¬Q i) a n ≤ hits (fun i => ¬Q i) a n :=
    hits_imp fun _ _ h => h.2
  change hits P a n + hits Q a n ≤ _
  linarith only [hits_and (P:=P) (Q:=Q) a n,hits_not Q a n,hh,hp]

theorem atom_error (T : Table) (hv : a+n ≤ T.M) (hn : 2 ≤ n) :
    1/(n:ℝ) ≤ 2 * T.E a n := by
  have hn' : 0 < n := by omega
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := T.rows.first_bias (a:=a) hn'
  have h₂ := T.cols.first_bias (a:=a) hn'
  change 1 - T.rows.degree a n (T.x a)/n ≤ _ at h₁
  change 1 - T.cols.degree a n (T.y a)/n ≤ _ at h₂
  have he : 1/2 ≤ (n:ℝ)*T.E a n := by
    have hu := div_le_div_of_nonneg_right (T.first_intersection hv hn') hp.le
    rw [add_div,add_div,div_self hp.ne'] at hu
    have hd : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
    unfold E
    linarith only [h₁,h₂,hu,hd]
  rw [div_le_iff₀ hp]
  linarith only [he]

end Table

end Directions.BandGap.Lift.Polar
