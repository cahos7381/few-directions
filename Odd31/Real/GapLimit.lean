/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapSize
public import Odd31.Real.GapLog

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! A logarithmic estimate on just the tower examples forces a Mahler gap. -/

open MeasureGrowth

def ceilingRate (q : ℝ) (n : ℕ) : ℝ :=
  (1+2/(n:ℝ)) * ((1+Real.log 3)/n + degreeFactor q * (Real.log n/n) + Real.log (mass q))

theorem ceilingRate_tendsto (q : ℝ) :
    Tendsto (ceilingRate q) atTop (nhds (Real.log (mass q))) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => Real.log (n:ℝ)/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hu : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  have hv : Tendsto (fun n : ℕ => (1+Real.log 3)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  unfold ceilingRate
  simpa only [add_zero,mul_zero,zero_add,one_mul] using
    (hu.const_add 1).mul ((hv.add (hr.const_mul (degreeFactor q))).add_const (Real.log (mass q)))

theorem lower_rate {q C : ℝ} {n k e : ℕ} (hn : 2≤n) (hl : n^3 ≤ k)
    (hu : 1+Real.log (1+k:ℝ) ≤ 1+Real.log 3+degreeFactor q * Real.log n + n*Real.log (mass q))
    (hd : n^2 * e ≤ (n+2)*k)
    (hC : 0<C) (hb : (k:ℝ) ≤ C*e*(1+Real.log (1+k:ℝ))) : 1 ≤ C * ceilingRate q n := by
  have hn' : 0<(n:ℝ) := by positivity
  have hk' : 0<(k:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity : 0<n^3) hl
  have he : (n:ℝ)^2 * e ≤ ((n:ℝ)+2)*k := by exact_mod_cast hd
  have hp : 0≤1+Real.log (1+k:ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have ht : (n:ℝ)^2*k ≤ C*((n:ℝ)+2)*k*(1+Real.log (1+k:ℝ)) := by
    calc
      _ ≤ (n:ℝ)^2 * (C*e*(1+Real.log (1+k:ℝ))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C*((n:ℝ)^2*e)*(1+Real.log (1+k:ℝ)) := by ring
      _ ≤ C*(((n:ℝ)+2)*k)*(1+Real.log (1+k:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hp
      _ = _ := by ring
  have hv : (n:ℝ)^2 ≤ C*((n:ℝ)+2)*(1+Real.log (1+k:ℝ)) := by
    apply le_of_mul_le_mul_right _ hk'
    convert ht using 1
    ring
  have hw := hv.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  unfold ceilingRate
  field_simp
  nlinarith only [hw]

end Boundary

end Directions.Critical
