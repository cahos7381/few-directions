module

public import Directions.Rotation.Volterra27Inverse

/-!
# An explicit obstruction from the whole-slice test
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

open intervalIntegral

variable {q : ℝ → ℝ} {a b D : ℝ}

/-- The whole-slice test uses the selected mass 1697/5000. -/
def signedWeight (q : ℝ → ℝ) (u : ℝ) :=
  |u-1697/5000| * q u - (12/25-1697/5000)*q u

theorem signed_integrable (hq : Monotone q) (a b : ℝ) :
    IntervalIntegrable (signedWeight q) volume a b :=
  (hq.intervalIntegrable.continuousOn_mul
    (g := fun u => |u-1697/5000|) (by fun_prop)).sub (hq.intervalIntegrable.const_mul _)

theorem integrate_linear (a b z c : ℝ) :
    (∫ u in a..b, (u-c) * z) = ((b-c)^2/2 - (a-c)^2/2) * z := by
  let F (u : ℝ) := (u-c)^2/2*z
  have der (u : ℝ) : HasDerivAt F ((u-c)*z) u := by
    convert ((((hasDerivAt_id' u).sub_const c).pow 2).div_const 2).mul_const z using 1
    norm_num
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => der u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]
  ring

theorem signed_left (hq : Monotone q) :
    (∫ u in (0:ℝ)..(1697/5000), signedWeight q u) ≤
      (((1697/5000-497/2500)^2/2 - (0-497/2500)^2/2)) * -q (497/2500) := by
  rw [← integrate_linear]
  apply integral_mono_on (by norm_num) (signed_integrable hq _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro u hu
  unfold signedWeight
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
  rcases le_total u (497/2500) with h | h
  · linarith only [mul_le_mul_of_nonpos_left (hq h) (sub_nonpos.mpr h)]
  · linarith only [mul_le_mul_of_nonneg_left (hq h) (sub_nonneg.mpr h)]

theorem signed_middle (hq : Monotone q) :
    (∫ u in (1697/5000:ℝ)..(12/25), signedWeight q u) ≤
      ((12/25-12/25)^2/2 - (1697/5000-12/25)^2/2) * q (497/2500) := by
  rw [← integrate_linear]
  apply integral_mono_on (by norm_num) (signed_integrable hq _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro u hu
  unfold signedWeight
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith only [mul_le_mul_of_nonpos_left (hq (show 497/2500 ≤ u by linarith only [hu.1]))
    (sub_nonpos.mpr hu.2)]

theorem signed_total (w : Window q) (hz : 0 ≤ q 0) (h : Medians q) :
    (∫ u in (0:ℝ)..1, signedWeight q u) ≤ 12021/100000 := by
  have hr : (∫ u in (12/25:ℝ)..1, signedWeight q u) ≤ 12021/100000 := by
    apply le_trans _ (w.weight_bound h)
    apply le_of_eq
    apply integral_congr
    rw [uIcc_of_le (by norm_num : (12/25:ℝ) ≤ 1)]
    intro u hu
    unfold signedWeight
    rw [abs_of_nonneg (by linarith only [hu.1] : 0 ≤ u - 1697/5000)]
    ring
  have hq : 0 ≤ q (497/2500) := hz.trans (w.mono (by norm_num))
  rw [← integral_add_adjacent_intervals (signed_integrable w.mono 0 (12/25))
    (signed_integrable w.mono _ _), ← integral_add_adjacent_intervals
    (signed_integrable w.mono 0 (1697/5000)) (signed_integrable w.mono _ _)]
  linarith only [signed_left w.mono, signed_middle w.mono, hr, hq]

/-- The normalization here puts both endpoints at most one in absolute
value. Hence D is the reciprocal of the asserted ratio. -/
theorem whole_bound (w : Window q) (hz : 0 ≤ q 0) (h : Medians q)
    (hd : (∫ u in (0:ℝ)..1, q u) = D)
    (hc : D / 2 + (D-1)*(1697/5000) ≤ ∫ u in (0:ℝ)..1, |u-1697/5000| * q u) :
    D ≤ 45961/69880 := by
  have hs := signed_total w hz h
  unfold signedWeight at hs
  rw [integral_sub (w.mono.intervalIntegrable.continuousOn_mul
    (g := fun u => |u-1697/5000|) (by fun_prop)) (w.mono.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, hd] at hs
  linarith only [hs, hc]

/-- The average forces a uniform lower bound on the last 13/25 of the ranks. -/
theorem window_of_mean (hq : Monotone q) (he : q 1 ≤ 1)
    (hd : 5/8 ≤ ∫ u in (0:ℝ)..1, q u) : Window q := by
  have h₁ := integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 12/25)
    hq.intervalIntegrable (intervalIntegrable_const (c := q (12/25))) (fun _ hu => hq hu.2)
  have h₂ := integral_mono_on (μ := volume) (by norm_num : (12/25:ℝ) ≤ 1)
    hq.intervalIntegrable (intervalIntegrable_const (c := (1:ℝ))) (fun _ hu => (hq hu.2).trans he)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  rw [← integral_add_adjacent_intervals
    (hq.intervalIntegrable : IntervalIntegrable q volume 0 (12/25)) hq.intervalIntegrable] at hd
  exact ⟨hq, by linarith only [hd,h₁,h₂], he⟩

end Directions.Volterra
