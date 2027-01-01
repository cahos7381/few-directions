/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TSCarry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Spike

open Label
open scoped Pointwise Topology

variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d}

theorem ratio (x : ℝ) :
    Tendsto (fun n : ℕ => (n+x)/n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=x)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [add_div,div_self (by positivity)]

theorem choose_norm (d : ℕ) :
    Tendsto (fun n : ℕ => (((n+d).choose d : ℕ):ℝ)/(n:ℝ)^d)
      atTop (𝓝 (1/(d.factorial:ℝ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := ((ratio (d+1)).mul ih).div_const ((d:ℝ)+1)
    rw [one_mul,div_div,mul_comm (d.factorial:ℝ)] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [←Simplex.rise_nat,←Simplex.rise_nat,pow_succ]
    have he := Simplex.rise_succ d (n+1)
    field_simp
    linear_combination -he

end Toric.Spike

end ComplexGap


end Directions.Critical
