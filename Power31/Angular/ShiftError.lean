/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RampTranslate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

def inputCost (l : ℕ) (ρ : ℝ) := 100*binFactor l*testCost l ρ

def shiftCost (l : ℕ) (H ρ : ℝ) := 4*(inputCost l ρ + 2*anchorCost l*ratioCap l H)

theorem inputCost_pos (l : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < inputCost l ρ := by
  have := binFactor_pos l
  have hu := testCost_pos l hρ
  unfold inputCost
  positivity

theorem shiftCost_pos (l : ℕ) {H ρ : ℝ} (hH : 1 ≤ H) (hρ : 0 < ρ) :
    0 < shiftCost l H ρ := by
  have hu := inputCost_pos l hρ
  have hv := anchorCost_pos l
  have hw := ratioCap_pos l hH
  unfold shiftCost
  positivity

namespace Table

variable {T : Table} {a n l i j k : ℕ} {H δ h s d ρ : ℝ}

theorem Shift.source_error (u : T.Shift a n l H δ h i j) (hρ : 0 < ρ) (hb : inBand s ρ) :
    |T.source a n l i j ρ s - T.volume a n l i * (smooth T.f a n ρ (s+h) - (s+h))| ≤
      T.volume a n l i * (inputCost l ρ * T.E a n + (40*δ/ρ)*(flat T.f a n + 1/n)) := by
  let S := T.selected a n l i
  let y := smooth T.f a n ρ (s+h) - (s+h)
  let z := fun k => T.pushed a n i j k ρ s - T.pull i j (T.v (T.y k)) s
  let D := (40*δ/ρ)*(flat T.f a n + 1/n)
  have he : |(∑ k ∈ S, z k) - T.volume a n l i * y| ≤ T.volume a n l i * D := by
    have hs : ∀ k ∈ S, |z k - y| ≤ D :=
      fun _ hk => u.single hρ hb (selected_iff.mp hk).2
    have ht := (abs_sum_le_sum_abs ..).trans (sum_le_sum hs)
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
    exact ht
  have hh : |T.source a n l i j ρ s - ∑ k ∈ S, z k| ≤
      T.volume a n l i * (inputCost l ρ * T.E a n) := by
    unfold S z source
    rw [sum_sub_distrib,sum_sub_distrib,sub_sub_sub_cancel_right]
    refine (u.pair.sum_input u.normal hρ hb).trans ?_
    unfold inputCost
    linarith only [mul_le_mul_of_nonneg_left u.pair.defect (testCost_pos l hρ).le]
  rw [mul_add]
  exact (abs_sub_le _ (∑ k ∈ S, z k) _).trans (add_le_add hh he)

theorem Pair.target_error (u : T.Pair a n l H i j) (s : ℝ) (hρ : 0 < ρ) :
    |T.targetRow a n l j ρ s - T.volume a n l j * (smooth T.f a n ρ s - s)| ≤
      T.volume a n l i * (2*anchorCost l*ratioCap l H*T.E a n) := by
  have he := ramp_signed T.mono a n (T.zone l j) (show s-ρ < s+ρ by linarith)
  rw [signed_eq,←sec_mean] at he
  rw [targetRow,sum_sub_distrib,sum_const,nsmul_eq_mul,←volume_card,mul_sub,
    sub_sub_sub_cancel_right]
  refine he.trans ?_
  have hv := (div_le_iff₀ u.vol_pos).mp u.ratio_le
  have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg (anchorCost_pos l).le (T.E_nonneg a n))
  linarith only [hh,u.swap.error]

/-- The smooth second differences almost translate. Crucially the first
term is proportional to the existing parent deviation. -/
theorem Shift.translate (u : T.Shift a n l H δ h i j) (hρ : 0 < ρ)
    (hb : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), inBand t ρ) :
    |T.ratio a n l i j * swing (smooth T.f a n ρ) s d -
      swing (smooth T.f a n ρ) (s+h) d| ≤
      (160*δ/ρ)*(flat T.f a n+1/n) + shiftCost l H ρ * T.E a n := by
  have ha := swing_bound (T.source a n l i j ρ) (smooth T.f a n ρ) s d h
    (T.volume a n l i) _ (fun _ ht => u.source_error hρ (hb _ ht))
  have hx : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ),
      |T.targetRow a n l j ρ t - T.volume a n l j * (smooth T.f a n ρ (t+0) - (t+0))| ≤
      T.volume a n l i * (2*anchorCost l*ratioCap l H*T.E a n) :=
    fun t _ => by simpa only [add_zero] using u.pair.target_error t hρ
  have hy := swing_bound (T.targetRow a n l j ρ) (smooth T.f a n ρ) s d 0
    (T.volume a n l j) _ hx
  rw [add_zero,abs_sub_comm] at hy
  rw [u.swing_eq hρ hb] at ha
  have hz := (abs_sub_le _ (swing (T.targetRow a n l j ρ) s d) _).trans (add_le_add hy ha)
  apply le_of_mul_le_mul_left _ u.pair.vol_pos
  rw [←abs_of_pos u.pair.vol_pos,←abs_mul,abs_of_pos u.pair.vol_pos,
    mul_sub,←mul_assoc,ratio,mul_div_cancel₀ _ u.pair.vol_pos.ne']
  refine hz.trans (le_of_eq ?_)
  unfold shiftCost
  ring

end Table

end Directions.BandGap.Lift.Polar
