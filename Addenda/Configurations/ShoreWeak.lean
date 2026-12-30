module

public import Addenda.Configurations.ShoreNegative

/-!
# Negative logarithmic gradient integral for weakly subharmonic functions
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

theorem neglog_perturb (hδ : 0 < δ) (hd : δ ≤ 1) (he : δ ≤ ε)
    (ha : |dx f z| ≤ M) (hb : |dy f z| ≤ M)
    (hx : |dx f z| < |dx u z|+δ) (hy : |dy f z| < |dy u z|+δ)
    (hl : 0 ≤ lap u z) (hp : lap u z ≤ lap f z) :
    neglog (max ε (max |dx u z| |dy u z|)) * lap u z ≤
      (sizeCap M+4)*lap f z - density δ f z := by
  let X := max ε (max |dx u z| |dy u z|)
  have hX : δ ≤ X := he.trans (le_max_left ..)
  have hx' : |dx f z| ≤ X+δ := hx.le.trans
    (add_le_add_left ((le_max_left ..).trans (le_max_right ..)) _)
  have hy' : |dy f z| ≤ X+δ := hy.le.trans
    (add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _)
  rw [density,← sub_mul]
  exact (mul_le_mul_of_nonneg_left hp (neglog_nonneg X)).trans
    (mul_le_mul_of_nonneg_right (logSize_neglog hδ hd hX ha hb hx' hy') (hl.trans hp))

theorem weak_entropy (hu : ContDiff ℝ 2 u) (hR : 0 < R) (hM : 0 < M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 ≤ lap u z) (hε : 0 < ε) :
    (∫ z in Q R, neglog (max ε (max |dx u z| |dy u z|)) * lap u z) ≤ halfBound R M := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε one_pos
  have he : δ ≤ 1 := min_le_right ..
  obtain ⟨t,ht⟩ := (perturb_controls hu hd hl).exists
  let f := perturb u t
  have hf : ContDiff ℝ 2 f := perturb_smooth hu t
  have ha : ∀ z ∈ Q (R+2), |dx f z| ≤ M+1 :=
    fun z hz => (ht z hz).1.le.trans (add_le_add (hx z hz) he)
  have hb : ∀ z ∈ Q (R+2), |dy f z| ≤ M+1 :=
    fun z hz => (ht z hz).2.1.le.trans (add_le_add (hy z hz) he)
  have hs := jamison_entropy_strict hf hR (show 1 ≤ M+1 by linarith) ha hb
    (fun z hz => (ht z hz).2.2.1) hd
  have hq := lap_integral_bound hf hR (fun z hz => ha z (box_subset_plus_two _ hz))
    (fun z hz => hb z (box_subset_plus_two _ hz))
  have hi : Integrable (fun z => (sizeCap (M+1)+4)*lap f z) (volume.restrict (Q R)) :=
    (box_lap_integrable hf R).integrable.const_mul _
  have hj := (entropy_integrable (entropy_density_cont hf hd) R).integrable
  refine le_trans (setIntegral_mono_on (gradient_log_integrable hu R hε) (hi.sub hj)
    (entropy_Q_compact R).measurableSet ?_) ?_
  · intro z hz
    have hz' := box_subset_plus_two R hz
    exact neglog_perturb hd he (min_le_left ..) (ha z hz') (hb z hz')
      (ht z hz').1 (ht z hz').2.1 (hl z hz') (ht z hz').2.2.2
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj, integral_const_mul]
  have hc : 0 ≤ sizeCap (M+1)+4 := by unfold sizeCap; positivity
  unfold halfBound
  linarith only [hs,mul_le_mul_of_nonneg_left hq hc]

end Wolff

end Directions
