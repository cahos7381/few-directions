module

public import Addenda.Results.JamisonWeakGradient

/-!
# A continuous truncation of the negative logarithm of the gradient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff

open MeasureTheory Filter
open scoped Topology Classical
variable {u f : ℂ → ℝ} {z : ℂ} {ε δ R M a b x y X : ℝ}

def neglog (t : ℝ) : ℝ := max 0 (-Real.log t)

def halfBound (R M : ℝ) : ℝ :=
  entropyCap R (M+1) (80*R+1) + (sizeCap (M+1)+4) * (8*R*(M+1))

theorem neglog_nonneg (t : ℝ) : 0 ≤ neglog t :=
  le_max_left ..

theorem neglog_mono (hx : 0 < x) (h : x ≤ y) : neglog y ≤ neglog x :=
  max_le_max le_rfl (neg_le_neg (Real.log_le_log hx h))

theorem gradient_log_cont (hu : ContDiff ℝ 2 u) (hε : 0 < ε) :
    Continuous (fun z => neglog (max ε (max |dx u z| |dy u z|))) := by
  have hc : Continuous (fun z => max ε (max |dx u z| |dy u z|)) :=
    continuous_const.max ((partial_c1 hu 1).continuous.abs.max (partial_c1 hu I).continuous.abs)
  exact continuous_const.max (hc.log (fun _ => (hε.trans_le (le_max_left ..)).ne')).neg

theorem gradient_log_integrable (hu : ContDiff ℝ 2 u) (R : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun z => neglog (max ε (max |dx u z| |dy u z|))*lap u z) (Q R) :=
  entropy_integrable ((gradient_log_cont hu hε).mul (entropy_lap_cont hu)) R

theorem logSize_le_max (hδ : 0 < δ) (hX : δ ≤ X) (hx : |x| ≤ X+δ) (hy : |y| ≤ X+δ) :
    logSize δ x y ≤ 4+Real.log X := by
  have hp := hδ.trans_le hX
  have hq : 0 < 2 * X := by positivity
  have ha := size_small hq (hx.trans (by linarith only [hX])) (hy.trans (by linarith only [hX]))
  rw [Real.log_mul (by norm_num) hp.ne'] at ha
  have ht : logSize δ x y ≤ logSize (2 * X) x y := by
    unfold logSize
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hδ.le (by linarith only [hX,hp]) 2) _)) (by norm_num)
  linarith only [ht,ha,Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]

theorem logSize_neglog (hδ : 0 < δ) (hd : δ ≤ 1) (hX : δ ≤ X)
    (ha : |x| ≤ M) (hb : |y| ≤ M) (hx : |x| ≤ X+δ) (hy : |y| ≤ X+δ) :
    neglog X ≤ (sizeCap M+4)-logSize δ x y := by
  have hp : 0 ≤ sizeCap M := by unfold sizeCap; positivity
  exact max_le (by linarith only [logSize_bound hδ hd ha hb])
    (by linarith only [logSize_le_max hδ hX hx hy,hp])

end Wolff

end Directions
