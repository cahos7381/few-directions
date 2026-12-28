module

public import Directions.Rotation.Volterra27Test

/-!
# The shorter of two unselected rank tails
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- The contribution of the two unselected outer tails of lengths x and y,
including their interaction with the middle of mass 1-m. -/
def benefit (f g : ℝ → ℝ) (m x y : ℝ) :=
  (1-m+x+y)/2 * (total f x + total g y) - (moment f x + moment g y)
    + (y-x)/2 * ((total g m-total f m)/2)

variable {f g : ℝ → ℝ} {m x y t : ℝ}

theorem total_average (hf : Monotone f) (hg : Monotone g) (m : ℝ) :
    total (average f g) m = (total f m + total g m)/2 :=
  average_integral hf hg (1-m)

theorem moment_average (hf : Monotone f) (hg : Monotone g) (m : ℝ) :
    moment (average f g) m = (moment f m + moment g m)/2 :=
  weighted_average hf hg (1-m) (fun u => 1-u) (by fun_prop)

theorem benefit_equal (hf : Monotone f) (hg : Monotone g) (m : ℝ) :
    benefit f g m m m = (1+m)*total (average f g) m - 2*moment (average f g) m := by
  unfold benefit
  rw [moment_average hf hg, total_average hf hg]
  ring

/-- The additional length on the longer tail is integrated against a
nonnegative linear weight. The imbalance bound is exactly what ensures this. -/
theorem longer_piece (hg : Monotone g) (hc : g 1 ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : y-x ≤ 1-m) :
    (1-m+x+y)/2 * (total g y - total g x) - (moment g y - moment g x)
      ≤ (y-x)/2 * (1-m) := by
  let c := (1-m+x+y)/2
  have he : (y-x)/2 * (1-m) = ∫ u in (1-y)..(1-x), (u-(1-c))*1 := by
    rw [integrate_linear]
    dsimp [c]
    ring
  rw [he,total_sub hg,moment_sub hg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable.const_mul _) (moment_integrable hg _ _)]
  refine intervalIntegral.integral_mono_on (sub_le_sub_left hxy _)
    ((hg.intervalIntegrable.const_mul _).sub (moment_integrable hg _ _))
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have hp : 0 ≤ u-(1-c) := by dsimp [c]; linarith only [hu.1,hd]
  have hu' : g u ≤ 1 := (hg (by linarith only [hu.2,hx])).trans hc
  have h := mul_le_mul_of_nonneg_left hu' hp
  dsimp [c] at h ⊢
  linarith only [h]

theorem shorter_bound (hf : Monotone f) (hg : Monotone g) (hc : g 1 ≤ 1)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hxy : x ≤ y) (hd : y-x ≤ 1-m)
    (he : x+y = 2*(m-t)) :
    cost (average f g) m t x ≤ benefit f g m m m - benefit f g m x y := by
  have h := longer_piece hg hc hx hxy hd
  have hub := (total_bounds hg hm).2
  rw [total_zero,sub_zero,sub_zero,sub_zero] at hub
  have htot := hub.trans (mul_le_of_le_one_right hm hc)
  unfold cost
  rw [benefit_equal hf hg, moment_average hf hg x, total_average hf hg x,
    total_average hf hg m]
  unfold benefit
  rw [show t = m-(x+y)/2 by linarith only [he]]
  linarith only [h,mul_le_mul_of_nonneg_left htot (sub_nonneg.mpr hxy)]

theorem tail_of_benefit (hf : Monotone f) (hg : Monotone g) (hf' : f 1 ≤ 1) (hg' : g 1 ≤ 1)
    (hm : 0 ≤ m) (hx : x ∈ Icc (0:ℝ) m) (hy : y ∈ Icc (0:ℝ) m)
    (hd : |x-y| ≤ 1-m) (he : x+y = 2*(m-t))
    (h : benefit f g m m m - benefit f g m x y ≤
      t + m/2*total (average f g) m - moment (average f g) m) :
    TailBound (average f g) m t := by
  rcases le_total x y with hxy | hyx
  · refine ⟨x,hx,(shorter_bound hf hg hg' hm hx.1 hxy ?_ he).trans h⟩
    exact (le_abs_self _).trans ((abs_sub_comm y x).le.trans hd)
  · have hh := shorter_bound hg hf hf' hm hy.1 hyx ((le_abs_self _).trans hd)
      ((add_comm y x).trans he)
    rw [show average g f = average f g by ext u; unfold average; rw [add_comm]] at hh
    refine ⟨y,hy,hh.trans (le_trans ?_ h)⟩
    unfold benefit
    exact le_of_eq (by ring)

end Directions.Volterra
