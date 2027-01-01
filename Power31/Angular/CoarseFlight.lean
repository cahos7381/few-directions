/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A uniform second difference on the central physical interval
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


def allowance (τ : ℝ) (Q : ℕ) := τ^2/(12*((Q:ℝ)+1))

theorem allowance_pos (hτ : 0 < τ) (Q : ℕ) : 0 < allowance τ Q := by
  unfold allowance;positivity

theorem allowance_steps (τ : ℝ) (Q : ℕ) : Q*(5*allowance τ Q) ≤ τ^2 := by
  unfold allowance
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<12*((Q:ℝ)+1))]
  linarith only [sq_nonneg τ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) (sq_nonneg τ)]

theorem Modulus.shrink (hc : Modulus G r e) (ht : t ≤ r) (he : e ≤ d) :
    Modulus G t d :=
  fun x y hx hy => (hc x y hx (hy.trans ht)).trans he

theorem central_second (h : Center a n b m τ) (hs : T.Sample a n H)
    (hf : T.Fine a n δ) (hδ : δ ≤ τ^2/4)
    (h₁ : Spread T.f a n (τ^2/4) σ) (hσ : 0 < σ)
    (h₂ : Spread T.f a n (anchorWidth τ U) ρ) (hρ : 0 < ρ)
    (h₃ : Spread T.f a n (allowance τ Q) η)
    (hN : 1 ≤ τ^2/4*n) (hN' : 1 ≤ allowance τ Q*n)
    (hU : 0 < U) (hu : 1 ≤ U*σ) (hm : 6*U ≤ m)
    (hQ : 0 < Q) (hq : 1 ≤ Q*ρ)
    (he : 200*T.E a n ≤ anchorWidth τ U*discount l)
    (he' : moveCost l H*T.E a n ≤ allowance τ Q)
    (hl : 16*discount l ≤ min σ η)
    (s d : ℝ) (hd : 0 ≤ d) (hleft : T.f b ≤ s-d) (hright : s+d ≤ T.f (b+m)) :
    |cdf T.f a n (s-d)-2*cdf T.f a n s+cdf T.f a n (s+d)| ≤ 50*τ^2 := by
  have hF := h.frame T.mono h₁ hσ
  obtain ⟨i,j,hp,hi,hi',hj,hj',hmin,hmax⟩ := anchor_pair h hs hF hU hu hm he h₂
  have hη := allowance_pos h.pos_ratio Q
  have hc := (h₃.modulus T.mono h.pos_n hN').shrink
    (mul_le_mul_of_nonneg_right (hl.trans (min_le_right ..)) hF.positive.le) le_rfl
  have hpos := (mul_pos hρ hF.positive).trans hmin
  obtain ⟨p,q,hmove⟩ := pair_motion hp hF (T.mono (h.left_le.trans hi))
    (T.mono (hi'.trans h.right_le)) (T.mono (h.left_le.trans hj))
    (T.mono (hj'.trans h.right_le)) rfl hpos.le (hl.trans (min_le_left ..)) hc he' hη.le
  have hstep : T.f (b+m)-T.f b < Q*(T.f j-T.f i) := by
    have hbound := (h.width T.mono hF).trans (le_mul_of_one_le_left hF.positive.le hq)
    rw [mul_assoc] at hbound
    exact hbound.trans_lt (mul_lt_mul_of_pos_left hmin (Nat.cast_pos.mpr hQ))
  have hc' := (h₁.modulus T.mono h.pos_n hN).shrink hmax
    (show 2*(τ^2/4) ≤ τ^2/2 by linarith)
  exact hmove.second (h.interior hf hδ) hpos hstep (by positivity)
    (allowance_steps τ Q) hc' s d hd hleft hright

end Coarse

end Directions.BandGap.Lift.Polar
