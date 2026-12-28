module

public import Directions.Reduction.Mantle27Mixture
public import Directions.Reduction.Mantle27FieldSlope

/-!
# Exact normal derivatives of logarithmic pair energies
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real

variable {s h a b : ℝ} {p q : ℂ}

theorem norm_liftZ_sq (a b : ℝ) : ‖liftZ a b‖^2 = a^2+b^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [liftZ,sq]

theorem log_liftZ (ha : a ≠ 0) (hh : 0 < h) :
    log ‖liftZ a h‖ - log |a| = π * h * slopeKernel h a := by
  have he : ‖liftZ a h‖^2 = |a|^2 * (1+(h/a)^2) := by
    rw [norm_liftZ_sq,sq_abs]
    field_simp
  have hl := congrArg log he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hl
  unfold slopeKernel
  generalize log (1+(h/a)^2) = u at hl ⊢
  field_simp
  linarith

theorem slope_fraction (hp : p.re ≠ q.re) :
    slope p q = (p.im-q.im)/(p.re-q.re) := by
  rcases lt_or_gt_of_ne hp with h|h
  · rw [slope_eq h,← neg_div_neg_eq (p.im-q.im) (p.re-q.re),neg_sub,neg_sub]
  rw [slope_symm,slope_eq h]

theorem projected_pair (hp : p.re ≠ q.re) (s h : ℝ) :
    project (liftZ s h) p - project (liftZ s h) q =
      ((p.re-q.re : ℝ):ℂ) * liftZ (s-slope p q) h := by
  rw [slope_fraction hp]
  simp only [project,liftZ,Complex.ofReal_sub,Complex.ofReal_div]
  have hn : (p.re:ℂ)-(q.re:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp)
  field_simp
  ring

def edgeKernel (s h : ℝ) (p q : ℂ) :=
  if p.re = q.re then 0 else slopeKernel h (s-slope p q)

theorem edgeKernel_nonneg (hh : 0 < h) (s : ℝ) (p q : ℂ) :
    0 ≤ edgeKernel s h p q := by
  unfold edgeKernel
  split
  · exact le_rfl
  exact slopeKernel_nonneg hh _

theorem edgeKernel_symm (s h : ℝ) (p q : ℂ) :
    edgeKernel s h p q = edgeKernel s h q p := by
  by_cases hp : p.re = q.re
  · simp [edgeKernel,hp]
  simp [edgeKernel,hp,Ne.symm hp,slope_symm p q]

theorem edgeKernel_log (hpq : project s p ≠ project s q) (hh : 0 < h) :
    log ‖project (liftZ s h) p - project (liftZ s h) q‖ -
      log ‖project s p - project s q‖ = π * h * edgeKernel s h p q := by
  by_cases hp : p.re = q.re
  · simp [edgeKernel,project,hp,sub_sub_sub_cancel_left]
  have he : project s p - project s q =
      ((p.re-q.re : ℝ):ℂ) * ((s-slope p q:ℝ):ℂ) := by
    simpa [liftZ] using projected_pair hp s 0
  have hn : s - slope p q ≠ 0 := by
    intro h₀
    apply sub_ne_zero.mpr hpq
    rw [he,h₀,Complex.ofReal_zero,mul_zero]
  have hz : ‖liftZ (s-slope p q) h‖ ≠ 0 := by
    intro he₀
    have hc := norm_liftZ_sq (s-slope p q) h
    rw [he₀,zero_pow (by decide)] at hc
    exact (ne_of_lt (show 0 < (s-slope p q)^2+h^2 by positivity)) hc
  have h₀ : ‖((p.re-q.re : ℝ):ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp))
  rw [projected_pair hp,he,norm_mul,norm_mul,log_mul h₀ hz,log_mul h₀ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hn)),
    add_sub_add_left_eq_sub,Complex.norm_real,Real.norm_eq_abs,edgeKernel,ite_eq_right hp]
  exact log_liftZ hn hh

end Directions.Mantle
