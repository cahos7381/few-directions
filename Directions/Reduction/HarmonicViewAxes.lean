module

public import Directions.Reduction.HarmonicViewMinimum
public import Directions.Reduction.JamisonCentralTrace

/-!
# All nonsingular real changes of axes are scaled projected coordinates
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

open Plex Trace
variable {a b c d : ℝ}

def coordinates (p y : ℂ) : ℝ × ℝ := ((y-p).re,(y-p).im)

def centered (μ : Measure ℂ) (p : ℂ) := μ.map (coordinates p)

theorem coordinates_continuous (p : ℂ) : Continuous (coordinates p) := by
  unfold coordinates
  fun_prop

theorem coordinates_sub (p y : ℂ) (z : ℝ × ℝ) :
    coordinates p y - z = coordinates (p+⟨z.1,z.2⟩) y := by
  apply Prod.ext <;> simp [coordinates] <;> ring

theorem scalar_ne (hd : a*d-b*c≠0) : (⟨-b,-d⟩ : ℂ) ≠ 0 := by
  intro he
  have hb := congrArg Complex.re he
  have hj := congrArg Complex.im he
  simp at hb hj
  simp [hb,hj] at hd

theorem parameter_nonreal (hd : a*d-b*c≠0) :
    ((⟨a,c⟩:ℂ)/(⟨-b,-d⟩:ℂ)).im ≠ 0 := by
  rw [Complex.div_im,← sub_div]
  rw [Complex.normSq_eq_norm_sq]
  apply div_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (scalar_ne hd)))
  change c*(-b)-a*(-d)≠0
  rwa [show c*(-b)-a*(-d)=a*d-b*c by ring]

theorem axes_formula (hd : a*d-b*c≠0) (p y : ℂ) :
    logMatrixSq a b c d (coordinates p y) =
      2 * Real.log (‖(⟨-b,-d⟩:ℂ)‖*gap ((⟨a,c⟩:ℂ)/(⟨-b,-d⟩:ℂ)) p y) := by
  let v := (⟨a,c⟩:ℂ)/(⟨-b,-d⟩:ℂ)
  let k : ℂ := ⟨-b,-d⟩
  have he : k * (project v y-project v p) =
      ((⟨a,c⟩:ℂ)*(y-p).re-k*(y-p).im) := by
    have hs : k*v=(⟨a,c⟩:ℂ) := mul_div_cancel₀ _ (scalar_ne hd)
    simp only [project,sub_re,sub_im,Complex.ofReal_sub]
    rw [←hs]
    ring
  rw [gap_symm,Frost.gap,← norm_mul,he,← show ((2:ℕ):ℝ)=2 by norm_num,
    ← Real.log_pow,Complex.sq_norm]
  unfold logMatrixSq coordinates
  congr 1
  simp only [Complex.normSq_apply,sub_re,mul_re,sub_im,mul_im,ofReal_re,ofReal_im,k]
  ring

theorem axes_log (hd : a*d-b*c≠0) (hne : y≠p) :
    logMatrixSq a b c d (coordinates p y) =
      2 * (Real.log ‖(⟨-b,-d⟩:ℂ)‖ + Real.log (gap ((⟨a,c⟩:ℂ)/(⟨-b,-d⟩:ℂ)) p y)) := by
  rw [axes_formula hd,Real.log_mul (norm_ne_zero_iff.mpr (scalar_ne hd))
    (gap_pos (parameter_nonreal hd) (Ne.symm hne)).ne']

theorem axes_minimum [IsFiniteMeasure μ] (h : Cloud L Q A μ C α B)
    (hm : ∀ v : ℂ, v.im≠0 → ∀ q : ℂ, U μ v p ≤ U μ v q) :
    MatrixMinimum (centered μ p) := by
  intro a b c d hd z
  let v := (⟨a,c⟩:ℂ)/(⟨-b,-d⟩:ℂ)
  let q : ℂ := p+⟨z.1,z.2⟩
  have hv : v.im≠0 := parameter_nonreal hd
  have hme : Measurable (fun x => logMatrixSq a b c d (x-z) - logMatrixSq a b c d x) := by
    unfold logMatrixSq
    fun_prop
  have he : (fun y => logMatrixSq a b c d (coordinates p y-z) -
      logMatrixSq a b c d (coordinates p y)) =ᵐ[μ]
      fun y => 2*(Real.log (gap v q y) - Real.log (gap v p y)) := by
    filter_upwards [avoids_eye h p,avoids_eye h q] with y hyp hyq
    rw [coordinates_sub,axes_log hd hyp,axes_log hd hyq]
    unfold v
    ring
  rw [centered,integral_map (coordinates_continuous p).measurable.aemeasurable
    hme.aestronglyMeasurable,integral_congr_ae he,integral_const_mul,
    integral_sub (view_log h hv q) (view_log h hv p)]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hm v hv q))

end HarmonicView

end Directions
