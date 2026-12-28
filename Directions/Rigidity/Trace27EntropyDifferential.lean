module

public import Directions.Rigidity.Trace27EntropyLocal

/-!
# Directional mean value identities for real functions on the complex plane
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

def partialAlong (u : ℂ → ℝ) (v z : ℂ) := fderiv ℝ u z v

theorem partial_c1 (hu : ContDiff ℝ 2 u) (v : ℂ) :
    ContDiff ℝ 1 (partialAlong u v) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem partial_cont (hu : ContDiff ℝ 1 u) (v : ℂ) :
    Continuous (partialAlong u v) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem mixed_cont (hu : ContDiff ℝ 2 u) (v w : ℂ) :
    Continuous (partialAlong (partialAlong u v) w) :=
  partial_cont (partial_c1 hu v) w

theorem deriv_ray (hu : Differentiable ℝ u) (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u (z+v*t)) (partialAlong u v (z+v*t)) t := by
  have he : HasDerivAt (fun t : ℝ => z+v*t) v t := by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).const_mul v).const_add z
  exact (hu _).hasFDerivAt.comp_hasDerivAt t he

theorem mean_ray (hu : Differentiable ℝ u) (z v : ℂ) (hh : 0 < h) :
    ∃ t ∈ Ioo (0:ℝ) h, partialAlong u v (z+v*t) = (u (z+v*h) - u z)/h := by
  have he := exists_hasDerivAt_eq_slope (fun t : ℝ => u (z+v*t))
    (fun t => partialAlong u v (z+v*t)) hh
    (hu.continuous.comp_continuousOn (by fun_prop)) (fun _ _ => deriv_ray hu z v _)
  simpa using he

def corner (u : ℂ → ℝ) (z v w : ℂ) (h : ℝ) :=
  u (z+v*h+w*h) - u (z+w*h) - (u (z+v*h) - u z)

theorem corner_swap (u : ℂ → ℝ) (z v w : ℂ) (h : ℝ) :
    corner u z v w h = corner u z w v h := by
  rw [corner,corner,add_right_comm z (v*h) (w*h)]
  ring

theorem mean_corner (hu : ContDiff ℝ 2 u) (z v w : ℂ) (hh : 0 < h) :
    ∃ t ∈ Ioo (0:ℝ) h, ∃ s ∈ Ioo (0:ℝ) h,
      partialAlong (partialAlong u v) w (z+v*t+w*s) = corner u z v w h / h^2 := by
  have hd := hu.differentiable (by norm_num)
  have hc := hu.continuous
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => u (z+w*h+v*t) - u (z+v*t))
    (fun t => partialAlong u v (z+w*h+v*t) - partialAlong u v (z+v*t))
    hh (by fun_prop) (fun _ _ => (deriv_ray hd _ _ _).sub (deriv_ray hd _ _ _))
  simp only [ofReal_zero,mul_zero,add_zero,sub_zero,
    add_right_comm z (w*h) (v*t),add_right_comm z (w*h) (v*h)] at he
  obtain ⟨s,hs,hg⟩ := mean_ray ((partial_c1 hu v).differentiable one_ne_zero) (z+v*t) w hh
  refine ⟨t,ht,s,hs,hg.trans ?_⟩
  rw [he,div_div,← sq,corner]
  ring

end Wolff
end Directions
