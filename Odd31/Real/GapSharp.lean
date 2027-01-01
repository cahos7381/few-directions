/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapMinimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Optimal order for all pairs of sizes, conditional precisely on
the positive real case of Lehmer's conjecture. -/

open MeasureGrowth

def OptimalGap : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ k r : ℕ, 2≤k → 3≤r →
    c * (max k r:ℕ) ≤ (minimum k r:ℝ) * LogCost k r ∧
    (minimum k r:ℝ) * LogCost k r ≤ 8 * (max k r:ℕ)

theorem optimal_of_log (h : LogGap) : OptimalGap := by
  obtain ⟨C,hC,h⟩ := h
  let B := max C 3
  have ha : C≤B := le_max_left _ _
  have hb : 3≤B := le_max_right _ _
  have hB := hC.trans_le ha
  refine ⟨B⁻¹,by positivity,fun k r hk hr => ⟨?_,minimum_upper hk hr⟩⟩
  obtain ⟨P,x,y,hp,hx,hy,hn,hs,hk',hr',he⟩ := realized hk hr
  have hi := h P x y hp hx hy hn hs
  dsimp only at hi
  rw [hk',hr',Nat.add_sub_cancel_left,he,mul_assoc] at hi
  have hv : 0≤(minimum k r:ℝ)*LogCost k r :=
    mul_nonneg (by positivity) (zero_le_one.trans (cost_one _ _))
  rw [inv_mul_le_iff₀ hB,Nat.cast_max]
  refine max_le (hi.trans (mul_le_mul_of_nonneg_right ha hv)) ?_
  calc
    (r:ℝ) ≤ 3*(minimum k r:ℝ) := by exact_mod_cast minimum_external hk hr
    _ ≤ B*(minimum k r:ℝ) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ _ := by rw [←mul_assoc];exact le_mul_of_one_le_right (by positivity) (cost_one _ _)

theorem log_of_optimal (h : OptimalGap) : LogGap := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c⁻¹,by positivity,fun P x y hp hx hy hn hs => ?_⟩
  let k := (sectionLine P x y).card
  let r := P.card-k
  let e := (lines P).card-k-1
  change (k:ℝ) ≤ c⁻¹*e*LogCost k r
  have hk : 2≤k := line_size hx hy hn
  have hr := (word_obstruction hp hx hy hn (k:=k) (r:=r) (e:=e)
    rfl rfl (by unfold e;omega) hs).1
  have hm : minimum k r ≤ e :=
    Nat.sInf_le (s:=attainable k r) ⟨P,x,y,hp,hx,hy,hn,hs,rfl,by unfold r at *;omega,rfl⟩
  rw [mul_assoc,le_inv_mul_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left k r)) hc.le).trans
    ((h k r hk hr).1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
      (zero_le_one.trans (cost_one _ _))))

theorem optimal_iff_real_lehmer : OptimalGap ↔ RealLehmer :=
  (show OptimalGap ↔ LogGap from ⟨log_of_optimal,optimal_of_log⟩).trans log_gap_iff_real_lehmer

end Boundary

end Directions.Critical
