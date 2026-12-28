module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Directions.Occupancy.Chart

/-!
# The C² radial profile for the quartic smoothing of log
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.BandGap


open Real Metric
open scoped ComplexConjugate
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {r t : ℝ} {z w a : ℂ} {K : Set ℂ} {σ : ℂ → ℝ}

namespace Radial

def profile (t : ℝ) : ℝ := if t ≤ 1 then -(3/4) + t - t^2/4 else log t / 2

def slope (t : ℝ) : ℝ := if t ≤ 1 then 1 - t/2 else t⁻¹/2

def bend (t : ℝ) : ℝ := if t ≤ 1 then -(1/2) else -(t^2)⁻¹/2

theorem glue {f g f' g' : ℝ → ℝ}
    (hf : ∀ t ≤ 1, HasDerivAt f (f' t) t)
    (hg : ∀ t ≥ 1, HasDerivAt g (g' t) t)
    (hv : f 1 = g 1) (hd : f' 1 = g' 1) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ 1 then f x else g x)
      (if t ≤ 1 then f' t else g' t) t := by
  rcases lt_trichotomy t 1 with h|h|h
  · rw [ite_eq_left h.le]
    apply (hf t h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact ite_eq_left (show x < 1 from hx).le
  · subst t
    rw [ite_eq_left le_rfl,← hasDerivWithinAt_univ,← (Iic_union_Ici : Iic (1:ℝ) ∪ Ici 1 = univ)]
    apply HasDerivWithinAt.union
    · exact (hf 1 le_rfl).hasDerivWithinAt.congr (fun x hx => ite_eq_left hx) (ite_eq_left le_rfl)
    · rw [hd]
      refine (hg 1 le_rfl).hasDerivWithinAt.congr ?_ (by simp [hv])
      intro x hx
      rcases (show 1 ≤ x from hx).eq_or_lt with h|h
      · rw [← h,ite_eq_left le_rfl,hv]
      exact ite_eq_right h.not_ge
  rw [ite_eq_right h.not_ge]
  apply (hg t h.le).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx
  exact ite_eq_right (show 1 < x from hx).not_ge

theorem has_profile (t : ℝ) : HasDerivAt profile (slope t) t := by
  unfold profile slope
  apply glue
  · intro x _
    convert (((hasDerivAt_id' x).const_add (-(3/4))).sub
      (((hasDerivAt_id' x).pow 2).div_const 4)) using 1
    ring
  · intro x hx
    exact (hasDerivAt_log (by linarith : x ≠ 0)).div_const 2
  · norm_num
  norm_num

theorem has_slope (t : ℝ) : HasDerivAt slope (bend t) t := by
  unfold slope bend
  apply glue
  · intro x _
    exact ((hasDerivAt_id' x).div_const 2).const_sub 1
  · intro x hx
    convert (((hasDerivAt_id' x).inv (by linarith : x ≠ 0)).div_const 2) using 1
    simp [div_eq_mul_inv]
  · norm_num
  norm_num

theorem bend_continuous : Continuous bend := by
  unfold bend
  refine continuous_if_le (f' := fun _ => (-(1/2):ℝ)) (g' := fun x : ℝ => -(x^2)⁻¹/2)
    continuous_id continuous_const continuousOn_const ?_ ?_
  · exact (((continuousOn_id' _ : ContinuousOn (fun x : ℝ => x) {x | 1 ≤ x}).pow 2).inv₀
      (fun x hx => pow_ne_zero 2 (by change 1 ≤ x at hx; linarith : x ≠ 0))).neg.div_const 2
  intro x hx
  change x = 1 at hx
  rw [hx]
  norm_num

theorem slope_smooth : ContDiff ℝ 1 slope := by
  rw [contDiff_one_iff_deriv,show deriv slope = bend from funext fun t => (has_slope t).deriv]
  exact ⟨fun t => (has_slope t).differentiableAt,bend_continuous⟩

theorem profile_smooth : ContDiff ℝ 2 profile := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,contDiff_succ_iff_deriv,
    show deriv profile = slope from funext fun t => (has_profile t).deriv]
  exact ⟨fun t => (has_profile t).differentiableAt,by simp,slope_smooth⟩

end Radial

end Directions.BandGap
