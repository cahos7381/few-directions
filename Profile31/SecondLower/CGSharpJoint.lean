/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpPair
public import Profile31.SecondUpper.CGTaperPair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Pull the sharp pair inequality back to the original size, using
monotonicity to lose nothing in the lower error. -/

open Real Fibres

variable {q : ℂ} {A : Finset ℂ} {e k K : ℕ} {x y : ℝ}

theorem loss_antitone (hx : 1≤x) (hxy : x≤y) : loss y≤loss x := by
  have hx' := zero_lt_one.trans_le hx
  have hy := hx'.trans_le hxy
  have hh := log_le_sub_one_of_pos (show 0<y/x by positivity)
  rw [log_div hy.ne' hx'.ne'] at hh
  field_simp at hh
  unfold loss
  rw [div_le_div_iff₀ hy hx']
  linarith only [hh,hxy,mul_nonneg (sub_nonneg.mpr hxy) (log_nonneg hx)]

theorem loss_le (hx : 64≤x) : loss x≤x := by
  have hp : 0<x := by linarith
  rw [loss,div_le_iff₀ hp]
  nlinarith [log_le_sub_one_of_pos hp]

theorem size_mono (hk : 2≤k) (hl : 64≤log (log k)) (hK : k≤K)
    (h : (K:ℝ)*(log (log K)-loss (log (log K))) ≤ (e:ℝ)*log K) :
    (k:ℝ)*(log (log k)-loss (log (log k))) ≤ (e:ℝ)*log k := by
  have hx : 2≤(k:ℝ) := by exact_mod_cast hk
  have hy : (k:ℝ)≤K := by exact_mod_cast hK
  have hp := log_pos (show 1<(k:ℝ) by linarith)
  have hq := log_pos (show 1<(K:ℝ) by linarith)
  have hg := log_le_log hp (log_le_log (by linarith) hy)
  have hf := sub_le_sub hg (loss_antitone (by linarith) hg)
  have ht := Taper.quotient hx hy (by linarith [log_le_sub_one_of_pos hp])
  apply (div_le_iff₀ hp).mp
  rw [mul_div_right_comm]
  apply (mul_le_mul ht hf (sub_nonneg.mpr (loss_le hl)) (by positivity)).trans
  rw [←mul_div_right_comm]
  exact (div_le_iff₀ hq).mpr h

theorem via_hull (hq : q≠0) (hk : 2≤A.card) (hl : 64≤log (log A.card))
    (hf : FreeTo q⁻¹ (depth (log (Taper.hull A q).card)+1)) :
    (A.card:ℝ)*(log (log A.card)-loss (log (log A.card))) ≤
      ((Tail.joint A q).card:ℝ)*log A.card := by
  let B := Taper.hull A q
  have hc : B.card=A.card+(Tail.joint A q).card := Taper.hull_card ..
  have ha : A.card≤B.card := by omega
  have hq' := inv_ne_zero hq
  have hh : Taper.hull A (q⁻¹)⁻¹ ⊆ B := by rw [inv_inv]
  have he := Taper.good_hull hq' hh
  have ht := Taper.good_total B q⁻¹
  have hm : (Taper.missed B q⁻¹).card ≤ (Tail.joint A q).card := by omega
  have hp := log_pos (show 1<(A.card:ℝ) by exact_mod_cast (show 1<A.card by omega))
  have hu := log_le_log hp (log_le_log (show 0<(A.card:ℝ) by positivity)
    (Nat.cast_le.mpr ha))
  have hv := finite hq' (hk.trans ha) (hl.trans hu) hf
  exact size_mono hk hl ha (hv.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm) (log_natCast_nonneg _)))

theorem joint (hs : Transcendental ℚ q) (hk : 2≤A.card) (hl : 64≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)-loss (log (log A.card))) ≤
      ((Tail.joint A q).card:ℝ)*log A.card := by
  have hq : q≠0 := fun h => hs (h.symm ▸ isAlgebraic_zero)
  have hs' : Transcendental ℚ q⁻¹ := fun h => hs (by simpa using h.inv)
  exact via_hull hq hk hl (of_transcendental hs' _)

theorem triangle (hs : Transcendental ℚ q) (hk : 2≤A.card)
    (hl : 64≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)-loss (log (log A.card))) ≤
      (excess A (ComplexGap.triangle q):ℝ)*log A.card := by
  have hq : q≠0 := fun h => hs (h.symm ▸ isAlgebraic_zero)
  exact (joint hs hk hl).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Tail.joint_le_triangle hk hq)) (log_natCast_nonneg _))

end Directions.Critical.ComplexGap.Sharp
