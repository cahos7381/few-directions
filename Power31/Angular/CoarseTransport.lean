/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseCenter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# The same physical translation controls every interior interval
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


theorem Frame.dist (hf : Frame f a n σ) (hx : f (low a n) ≤ x) (hx' : x ≤ f (high a n))
    (hy : f (low a n) ≤ y) (hy' : y ≤ f (high a n)) :
    |x-y| ≤ span f a n :=
  abs_sub_le_iff.mpr ⟨(sub_le_sub hx' hy).trans hf.width,(sub_le_sub hy' hx).trans hf.width⟩

theorem shift_error (hp : T.Pair a n l H i j) (hz : T.zone l i k)
    (h₁ : |T.f j-T.f i| ≤ S) (h₂ : |T.f k-T.f i| ≤ S) :
    |T.f (T.across j k)-T.f k-(T.f j-T.f i)| ≤ 16*discount l*S := by
  let r := T.v (T.y k)-T.v (T.x j)
  have hr : 1/8 ≤ r := T.wide _ (T.left j) _ (T.right k)
  have hm : 0 < r := (by norm_num : (0:ℝ)<1/8).trans_le hr
  have he : r*(T.f (T.across j k)-T.f k-(T.f j-T.f i)) =
      (T.v (T.y i)-T.v (T.y k))*(T.f j-T.f i) +
      (T.v (T.x j)-T.v (T.x i))*(T.f k-T.f i) := by
    unfold r
    linarith only [hp.rect hz]
  have hy := Table.zone_close hz
  have hx := hp.close
  rw [abs_sub_comm] at hy hx
  have h₃ := mul_le_mul hy h₁ (abs_nonneg _) (disc_pos l).le
  have h₄ := mul_le_mul hx h₂ (abs_nonneg _) (disc_pos l).le
  rw [←abs_mul] at h₃ h₄
  have hb := (abs_add_le _ _).trans (add_le_add h₃ h₄)
  rw [←he,abs_mul,abs_of_pos hm] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hr
    (abs_nonneg (T.f (T.across j k)-T.f k-(T.f j-T.f i)))]

theorem transport (hp : T.Pair a n l H i j) (hf : Frame T.f a n σ)
    (hi : T.f (low a n) ≤ T.f i) (hi' : T.f i ≤ T.f (high a n))
    (hj : T.f (low a n) ≤ T.f j) (hj' : T.f j ≤ T.f (high a n))
    (hh : h=T.f j-T.f i) (hd : 16*discount l ≤ σ)
    (hc : Modulus (cdf T.f a n) (16*discount l*span T.f a n) (2*e))
    (he : moveCost l H*T.E a n ≤ e)
    (hx : T.f (low a n) ≤ x) (hy : y ≤ T.f (high a n)) (hxy : x ≤ y)
    (hu : T.f (low a n) ≤ x+h) (hv : y+h ≤ T.f (high a n)) :
    inc (cdf T.f a n) x y ≤
      T.ratio a n l i j*(inc (cdf T.f a n) (x+h) (y+h)+4*e)+e := by
  let R := 16*discount l*span T.f a n
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (disc_pos l).le) hf.positive.le
  have hs : R ≤ σ*span T.f a n := mul_le_mul_of_nonneg_right hd hf.positive.le
  let X := x+h-R
  let Y := y+h+R
  have hl : T.f a < X := by unfold X;linarith only [hu,hs,hf.left]
  have hb : Y < T.f (a+n) := by unfold Y;linarith only [hv,hs,hf.right]
  have hX : X ≤ x+h := sub_le_self _ hr
  have hY : y+h ≤ Y := le_add_of_nonneg_right hr
  have h' := hp.transport (slice_half T.mono x y) (slice_half T.mono X Y)
  have hmap : ∀ k ∈ bar a n, T.zone l i k → x ≤ T.f k ∧ T.f k < y →
      T.across j k ∈ bar a n ∧ X ≤ T.f (T.across j k) ∧ T.f (T.across j k) < Y := by
    intro k _ hz h
    have h₁ := hf.dist hj hj' hi hi'
    have h₂ := hf.dist (hx.trans h.1) (h.2.le.trans hy) hi hi'
    have h₃ := abs_le.mp (shift_error hp hz h₁ h₂)
    rw [←hh] at h₃
    have h₄ : X ≤ T.f (T.across j k) := by
      unfold X R
      linarith only [h₃.1,h.1]
    have h₅ : T.f (T.across j k) < Y := by
      unfold Y R
      linarith only [h₃.2,h.2]
    exact ⟨Table.inside_of_between T.mono (hl.trans_le h₄) (h₅.trans hb),h₄,h₅⟩
  have hfinal := h' hmap
  rw [←cdf_inc T.f _ _ hxy,←cdf_inc T.f _ _ (show X ≤ Y by linarith)] at hfinal
  have hleft := hc X (x+h) hX (show x+h-X ≤ R by unfold X;linarith)
  have hright := hc (y+h) Y hY (show Y-(y+h) ≤ R by unfold Y;linarith)
  refine hfinal.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hp.ratio_pos.le) he)
  unfold inc at *
  linarith only [hleft,hright]

theorem pair_motion (hp : T.Pair a n l H i j) (hf : Frame T.f a n σ)
    (hi : T.f (low a n) ≤ T.f i) (hi' : T.f i ≤ T.f (high a n))
    (hj : T.f (low a n) ≤ T.f j) (hj' : T.f j ≤ T.f (high a n))
    (hh : h=T.f j-T.f i) (hh' : 0 ≤ h)
    (hd : 16*discount l ≤ σ)
    (hc : Modulus (cdf T.f a n) (16*discount l*span T.f a n) (2*e))
    (he : moveCost l H*T.E a n ≤ e) (he' : 0 ≤ e) :
    ∃ p q, Motion (cdf T.f a n) (T.f (low a n)) (T.f (high a n)) h p q (5*e) := by
  refine motion_of_ratios hp.ratio_pos hp.swap.ratio_pos hp.unit he' ?_ ?_
  · intro x y hx hy hb
    exact transport hp hf hi hi' hj hj' hh hd hc he hx (by linarith) hy (by linarith) hb
  intro x y hx hy hb
  have h₁ := transport hp.swap hf hj hj' hi hi' (show -h=T.f i-T.f j by linarith)
    hd hc he (by linarith : T.f (low a n) ≤ x+h) hb (by linarith)
    (by linarith) (by linarith)
  simpa only [add_neg_cancel_right] using h₁

end Coarse

end Directions.BandGap.Lift.Polar
