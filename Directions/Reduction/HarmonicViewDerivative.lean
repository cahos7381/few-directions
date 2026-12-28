module

public import Directions.Reduction.HarmonicViewDisk

/-!
# Differentiating a bounded logarithmic profile
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}
variable {f : ℂ → ℂ}


variable [IsFiniteMeasure μ]

theorem Bounded.derivative (hf : Bounded μ f) (hw : ‖w‖<1) :
    HasDerivAt (profile μ f) (resolvent μ f 1 w) w := by
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  have ht : Metric.closedBall (0:ℂ) r ∈ 𝓝 w :=
    Metric.closedBall_mem_nhds_of_mem (by simpa using hr)
  have hb : ∀ᵐ x ∂μ, ∀ z ∈ Metric.closedBall (0:ℂ) r,
      ‖f x ^ 1 / (1+z*f x)‖ ≤ 1/(1-r) := by
    filter_upwards [hf.bound] with x hx
    exact fun z hz => rational_bound (by simpa using hz) hr' hx 1
  have hd : ∀ᵐ x ∂μ, ∀ z ∈ Metric.closedBall (0:ℂ) r,
      HasDerivAt (fun z => Complex.log (1+z*f x)) (f x ^ 1 / (1+z*f x)) z := by
    filter_upwards [hf.bound] with x hx
    intro z hz
    have hz' : ‖z‖≤r := by simpa using hz
    simpa using (((hasDerivAt_id' z).mul_const (f x)).const_add (1:ℂ)).clog
      (slit (hz'.trans_lt hr') hx)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z x => Complex.log (1+z*f x)) (F':=fun z x => f x ^ 1 / (1+z*f x))
    ht (.of_forall fun z => (hf.log_meas z).aestronglyMeasurable) (hf.log_int hw)
    (hf.rational w 1).aestronglyMeasurable hb (integrable_const _) hd).2

theorem Bounded.profile_re (hf : Bounded μ f) (hw : ‖w‖<1) :
    (profile μ f w).re = ∫ x, Real.log ‖1+w*f x‖ ∂μ := by
  symm
  simp_rw [←Complex.log_re]
  exact integral_re (hf.log_int hw)

omit [IsFiniteMeasure μ] in
theorem profile_zero (μ : Measure ℂ) (f : ℂ → ℂ) : profile μ f 0 = 0 := by
  simp [profile]

theorem disk_constant {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖<1 → DifferentiableAt ℂ g w)
    (hm : ∀ w : ℂ, ‖w‖<1 → (g 0).re ≤ (g w).re)
    (hw : ‖w‖<1) : Complex.exp (-g w) = Complex.exp (-g 0) := by
  let F := fun z => Complex.exp (-g z)
  let S := Metric.ball (0:ℂ) 1
  have hd : DifferentiableOn ℂ F S := by
    intro z hz
    exact (hg z (by simpa [S] using hz)).neg.cexp.differentiableWithinAt
  have hmax : IsMaxOn (norm ∘ F) S 0 := by
    intro z hz
    change ‖Complex.exp (-g z)‖ ≤ ‖Complex.exp (-g 0)‖
    rw [Complex.norm_exp,Complex.norm_exp,neg_re,neg_re,Real.exp_le_exp,neg_le_neg_iff]
    exact hm z (by simpa [S] using hz)
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    Metric.isOpen_ball hd (Metric.mem_ball_self zero_lt_one) hmax (show w∈S by simpa [S] using hw)

theorem disk_deriv_zero {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖<1 → DifferentiableAt ℂ g w)
    (hm : ∀ w : ℂ, ‖w‖<1 → (g 0).re ≤ (g w).re)
    (hw : ‖w‖<1) (h : HasDerivAt g z w) : z=0 := by
  have he : (fun u => Complex.exp (-g u)) =ᶠ[𝓝 w] (fun _ => Complex.exp (-g 0)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with u hu
    exact disk_constant hg hm hu
  have hc := (he.hasDerivAt_iff.mp h.neg.cexp).unique (hasDerivAt_const _ _)
  exact neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (Complex.exp_ne_zero _))

theorem Bounded.min_zero (hf : Bounded μ f)
    (hm : ∀ w : ℂ, ‖w‖<1 → 0 ≤ (profile μ f w).re)
    (hw : ‖w‖<1) : (profile μ f w).re = 0 := by
  have he := disk_constant (fun _ h => (hf.derivative h).differentiableAt)
    (fun w h => by simpa [profile_zero] using hm w h) hw
  have ht := congrArg norm he
  simpa [Complex.norm_exp,profile_zero] using ht

theorem Bounded.resolvent_one [IsFiniteMeasure ν] {g : ℂ → ℂ}
    (hf : Bounded μ f) (hg : Bounded ν g)
    (hm : ∀ w : ℂ, ‖w‖<1 → (profile ν g w).re ≤ (profile μ f w).re)
    (hw : ‖w‖<1) : resolvent μ f 1 w = resolvent ν g 1 w := by
  apply sub_eq_zero.mp
  refine disk_deriv_zero (g:=fun z => profile μ f z - profile ν g z)
    (fun _ h => ((hf.derivative h).sub (hg.derivative h)).differentiableAt)
    ?_ hw ((hf.derivative hw).sub (hg.derivative hw))
  intro z hz
  simpa [profile_zero,sub_re,sub_nonneg] using hm z hz

end HarmonicView

end Directions
