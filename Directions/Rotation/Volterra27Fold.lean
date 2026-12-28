module

public import Directions.Rotation.Volterra27Transfer

/-!
# From the whole-slice test to a folded first moment
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g q : ℝ → ℝ} {t D : ℝ}

theorem Shape.whole_cost (h : Shape f g)
    (ht : PassAt 1 (slice f g) (posTail f 1) (negTail g 1) t) :
    cost (average f g) 1 t (1-t) ≤
      t + 1/2 * total (average f g) 1 - moment (average f g) 1 := by
  have hm : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨p,n,ip,inn,hp,hn,he,hc⟩ := h.pass_subtract hm ht
  obtain ⟨x,hx,y,hy,hxy,hd,hs⟩ := h.outer_saving hm hp hn he
  have h₁ : x ≤ y := by linarith only [(abs_le.mp hd).2]
  have h₂ : y-x ≤ 1-1 := by linarith only [(abs_le.mp hd).1]
  have hh := shorter_bound h.mono h.mono' h.cap' zero_le_one hx.1 h₁ h₂ hxy
  rw [show x = 1-t by linarith only [h₁,h₂,hxy]] at hh hs
  exact hh.trans ((sub_le_sub_left hs _).trans hc)

theorem fold_tail (hq : Monotone q) (t : ℝ) :
    (∫ u in t..1, (u-t)*q u) = (1-t)*total q (1-t) - moment q (1-t) := by
  unfold total moment
  rw [sub_sub_cancel,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hq.intervalIntegrable.const_mul _)
      (moment_integrable hq _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem fold_initial (hq : Monotone q) (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, (t-u)*q u) =
      (∫ u in t..1, (u-t)*q u) - (∫ u in (0:ℝ)..1, (u-t)*q u) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable.continuousOn_mul (g := fun u => u-t)
      (a := 0) (b := t) (by fun_prop)) (hq.intervalIntegrable.continuousOn_mul (by fun_prop)),
    sub_add_cancel_right, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro u _
  ring

theorem folded_identity (hq : Monotone q) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, |u-t| * q u) =
    2*((1-t)*total q (1-t) - moment q (1-t)) -
      ((1-t)*total q 1 - moment q 1) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun u => |u-t| * q u) volume a b :=
    hq.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hl : (∫ u in (0:ℝ)..t, |u-t| * q u) = ∫ u in (0:ℝ)..t, (t-u)*q u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2),neg_sub]
  have hr : (∫ u in t..1, |u-t| * q u) = ∫ u in t..1, (u-t)*q u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.2]
    intro u hu
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  have hf : (∫ u in (0:ℝ)..1, (u-t)*q u) = (1-t)*total q 1 - moment q 1 := by
    unfold total moment
    rw [sub_self,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hq.intervalIntegrable.const_mul _)
        (moment_integrable hq _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t 1),
    hl,hr,fold_initial hq ht.1,hf,fold_tail hq]
  ring

theorem Shape.whole_lower (h : Shape f g) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : PassAt 1 (slice f g) (posTail f 1) (negTail g 1) t) :
    total (average f g) 1 / 2 + (total (average f g) 1 - 1)*t ≤
      ∫ u in (0:ℝ)..1, |u-t| * average f g u := by
  rw [folded_identity (average_mono h.mono h.mono') ht]
  have hw := h.whole_cost hc
  unfold cost at hw
  linarith only [hw]

end Directions.Volterra
