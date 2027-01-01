/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapLog

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! From exponential word growth to the geometric bound. -/

open MeasureGrowth

theorem log_gap_of_exponential (h : BinaryGrowth) : LogGap := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨logConstant a,logConstant_pos ha,fun P x y hp hx hy hn hs => ?_⟩
  let k := (sectionLine P x y).card
  let r := P.card-k
  let e := (lines P).card-k-1
  change (k:ℝ) ≤ logConstant a * e * LogCost k r
  obtain ⟨hr,he,q,hq,hu⟩ :=
    word_obstruction hp hx hy hn (k:=k) (r:=r) (e:=e) rfl rfl (by unfold e;omega) hs
  by_cases hk : 0<k
  · obtain ⟨d,hd,hk'⟩ := choose_length hk (by omega : 0<e)
    have hi : a^d*r ≤ 6*(k:ℝ)+2*r := by
      refine (mul_le_mul_of_nonneg_right (h q hq d) (by positivity : 0≤(r:ℝ))).trans ?_
      exact_mod_cast hu d hd
    calc
      (k:ℝ) ≤ 10*e*((d:ℝ)+1) := by exact_mod_cast hk'
      _ = 10*((d:ℝ)+1)*e := by ring
      _ ≤ logConstant a * LogCost k r * e :=
        mul_le_mul_of_nonneg_right (estimate_length ha (by omega) hi) (by positivity)
      _ = _ := by ring
  rw [Nat.eq_zero_of_not_pos hk,Nat.cast_zero]
  have := logConstant_pos ha
  have : 0<LogCost 0 r := zero_lt_one.trans_le (cost_one _ _)
  positivity

theorem log_gap_of_lehmer (h : RealLehmer) : LogGap :=
  log_gap_of_exponential (exponential_of_lehmer h)

end Boundary

end Directions.Critical
