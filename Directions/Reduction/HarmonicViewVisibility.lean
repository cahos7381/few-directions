module

public import Directions.Reduction.HarmonicViewCayley

/-!
# Logarithmic views at a fixed observer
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
open Frost BandGap Fekete
variable {ι : Type*} {L : Filter ι} [L.NeBot] {Q A : ι → Finset ℂ}
  {C α B : ℝ} {Λ : Measure ℂ} {p q : ℂ}

theorem positive_gain (v : ℂ) : 0<Frost.gain v := by
  unfold Frost.gain
  positivity

variable [IsFiniteMeasure μ]

theorem view_log (h : Cloud L Q A μ C α B) (hv : v.im≠0) (p : ℂ) :
    Integrable (fun y => Real.log (gap v p y)) μ :=
  (h.integral_error (positive_gain v) (gain_bound hv p) (gap_left v p) one_pos).1

theorem avoids_eye (h : Cloud L Q A μ C α B) (p : ℂ) : ∀ᵐ y ∂μ, y≠p := by
  have ha := Frost.null_singleton
    (h.small_balls (positive_gain I) (gain_bound (show I.im≠0 by simp) p)) h.exponent
  filter_upwards [ha] with y hy hpy
  rw [hpy,gap_zero] at hy
  exact (lt_irrefl _ hy)

theorem eye_ring (h : Cloud L Q A μ C α B) (p : ℂ) : OnRing (visible μ p) := by
  apply (ae_map_iff (visible_measurable p).aemeasurable
    (isClosed_eq continuous_norm (continuous_const (y:=(1:ℝ)))).measurableSet).mpr
  filter_upwards [avoids_eye h p] with y hy using code_norm (sub_ne_zero.mpr hy)

theorem eye_potential (h : Cloud L Q A μ C α B) (hv : v.im≠0) (p : ℂ) :
    Bearing.potential (visible μ p) v = U μ v p - U μ I p := by
  have hme : Measurable (Bearing.kernel v) := by
    unfold Bearing.kernel Bearing.form
    fun_prop
  rw [Bearing.potential,visible,integral_map (visible_measurable p).aemeasurable
    hme.aestronglyMeasurable,U,U,logValue,logValue,← integral_sub (view_log h hv p)
      (view_log h (by simp) p)]
  refine integral_congr_ae ?_
  filter_upwards [avoids_eye h p] with y hy
  rw [code_sub_swap]
  exact Bearing.kernel_delta hv (Ne.symm hy)

end HarmonicView

end Directions
