module

public import Directions.Rigidity.Mantle27Level

/-!
# Piecewise linear tests of a closed interval
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric

def roof (s r x : ℝ) := max (r-|x-s|) 0

def ramp (s r R x : ℝ) := (roof s R x-roof s r x)/(R-r)

variable {s r R x y : ℝ}

theorem roof_continuous (s r : ℝ) : Continuous (roof s r) := by
  unfold roof
  fun_prop

theorem roof_lipschitz (s r x y : ℝ) :
    |roof s r x-roof s r y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  simpa using abs_abs_sub_abs_le_abs_sub (x-s) (y-s)

theorem roof_affine {s r x : ℝ} (hx : x ≠ s) (hr : |x-s| ≠ r) :
    ∀ᶠ a in 𝓝 0, roof s r (x+a) + roof s r (x-a) = 2*roof s r x := by
  have hp : Tendsto (fun a : ℝ => x+a-s) (𝓝 0) (𝓝 (x-s)) := by
    simpa using (show Continuous (fun a : ℝ => x+a-s) from by fun_prop).tendsto 0
  have hm : Tendsto (fun a : ℝ => x-a-s) (𝓝 0) (𝓝 (x-s)) := by
    simpa using (show Continuous (fun a : ℝ => x-a-s) from by fun_prop).tendsto 0
  rcases lt_or_gt_of_ne hr with h|h
  · have ha : ∀ᶠ a in 𝓝 0, |x+a-s| + |x-a-s| = 2*|x-s| := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx) with ht|ht
      · filter_upwards [hp.eventually (gt_mem_nhds ht),hm.eventually (gt_mem_nhds ht)]
          with a hp' hm'
        rw [abs_of_neg hp',abs_of_neg hm',abs_of_neg ht]
        ring
      filter_upwards [hp.eventually (lt_mem_nhds ht),hm.eventually (lt_mem_nhds ht)]
        with a hp' hm'
      rw [abs_of_pos hp',abs_of_pos hm',abs_of_pos ht]
      ring
    filter_upwards [ha,hp.abs.eventually (gt_mem_nhds h),hm.abs.eventually (gt_mem_nhds h)]
      with a ha' hp' hm'
    rw [roof,roof,roof,max_eq_left (sub_nonneg.mpr hp'.le),
      max_eq_left (sub_nonneg.mpr hm'.le),max_eq_left (sub_nonneg.mpr h.le)]
    linarith
  filter_upwards [hp.abs.eventually (lt_mem_nhds h),hm.abs.eventually (lt_mem_nhds h)]
    with a hp' hm'
  rw [roof,roof,roof,max_eq_right (sub_nonpos.mpr hp'.le),
    max_eq_right (sub_nonpos.mpr hm'.le),max_eq_right (sub_nonpos.mpr h.le)]
  ring

theorem roof_affine_ae (s r : ℝ) :
    ∀ᵐ x : ℝ, ∀ᶠ a in 𝓝 0, roof s r (x+a) + roof s r (x-a) = 2*roof s r x := by
  have ha (z : ℝ) : ∀ᵐ x : ℝ, x ≠ z := by rw [ae_iff]; simp
  filter_upwards [ha s,ha (s+r),ha (s-r)] with x hx hp hm
  apply roof_affine hx
  intro he
  rcases le_total x s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    exact hm (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
  exact hp (by linarith)

theorem ramp_continuous (s r R : ℝ) : Continuous (ramp s r R) :=
  ((roof_continuous s R).sub (roof_continuous s r)).div_const _

theorem ramp_nonneg (h : r < R) (s x : ℝ) : 0 ≤ ramp s r R x :=
  div_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub_right h.le _)
    le_rfl)) (sub_nonneg.mpr h.le)

theorem ramp_le_one (h : r < R) (s x : ℝ) : ramp s r R x ≤ 1 := by
  rw [ramp,div_le_one (sub_pos.mpr h)]
  apply (max_sub_max_le_max _ _ _ _).trans
  rw [sub_sub_sub_cancel_right,sub_self,max_eq_left (sub_nonneg.mpr h.le)]

theorem ramp_inner (h : r < R) (hx : x ∈ closedBall s r) : ramp s r R x = 1 := by
  rw [mem_closedBall,Real.dist_eq] at hx
  rw [ramp,roof,roof,max_eq_left (sub_nonneg.mpr (hx.trans h.le)),
    max_eq_left (sub_nonneg.mpr hx),sub_sub_sub_cancel_right,div_self (sub_pos.mpr h).ne']

theorem ramp_outer (h : r < R) (hx : x ∉ closedBall s R) : ramp s r R x = 0 := by
  rw [mem_closedBall,Real.dist_eq,not_le] at hx
  rw [ramp,roof,roof,max_eq_right (sub_nonpos.mpr hx.le),
    max_eq_right (sub_nonpos.mpr (h.trans hx).le),sub_zero,zero_div]

theorem ramp_norm (h : r < R) (s x : ℝ) : ‖ramp s r R x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (ramp_nonneg h _ _)]
  exact ramp_le_one h _ _

theorem ramp_lipschitz (h : r < R) (s x y : ℝ) :
    |ramp s r R x-ramp s r R y| ≤ 2/(R-r) * |x-y| := by
  rw [ramp,ramp,← sub_div,abs_div,abs_of_pos (sub_pos.mpr h),
    show 2/(R-r) * |x-y| = (|x-y|+|x-y|)/(R-r) by ring]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h.le)
  rw [show roof s R x - roof s r x - (roof s R y - roof s r y) =
    (roof s R x - roof s R y) - (roof s r x - roof s r y) by ring]
  exact (abs_sub _ _).trans (add_le_add (roof_lipschitz _ _ _ _) (roof_lipschitz _ _ _ _))

theorem ramp_affine_ae (s r R : ℝ) :
    ∀ᵐ x : ℝ, ∀ᶠ a in 𝓝 0, ramp s r R (x+a) + ramp s r R (x-a) = 2*ramp s r R x := by
  filter_upwards [roof_affine_ae s R,roof_affine_ae s r] with x h₁ h₂
  filter_upwards [h₁,h₂] with a h₁' h₂'
  rw [ramp,ramp,ramp,← add_div,← mul_div_assoc]
  congr 1
  linarith

end Directions.Mantle
