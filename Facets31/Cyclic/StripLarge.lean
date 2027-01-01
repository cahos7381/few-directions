/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripZero

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open Real Fibres GrowthTypes
variable {d k : ℕ} {b : Bool} {T : Finset Point}

theorem larger (hl : Law T d b) (hd : 2≤d) (mark : ℕ → Bool) :
    Tendsto (normalized T mark) atTop atTop := by
  obtain ⟨c,hc,hu⟩ := hl.lower
  apply tendsto_atTop.mpr
  intro a
  let R := max a 1
  have hp : 0<R := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [scale,scale_small d (9*R^d/c) (by positivity) true] with k hh hs
  obtain ⟨hk,hl,hll,_,hw,hf⟩ := hh
  have hn := zero_lt_one.trans_le hl
  have hv := zero_lt_one.trans_le hll
  have hk' : 0<(k:ℝ) := by positivity
  refine (le_max_left a 1).trans (le_of_not_gt (fun h => ?_))
  unfold normalized at h
  rw [div_lt_iff₀ (by positivity)] at h
  obtain ⟨A,hA,he⟩ := minimum_attained T hk (mark k)
  have hlw := hu A (hA.1.symm ▸ hk)
  rw [he,hA.1] at hlw
  have hlow := (le_mul_of_one_le_right (by positivity) (one_factor b k)).trans hlw
  have h₂ : W k^2 ≤ 9*log k^d := by
    calc
      _ ≤ (3*log k)^2 := pow_le_pow_left₀ (zero_le_one.trans (one_W k)) hw _
      _ = 9*log k^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hd) (by norm_num)
  have hupp := pow_le_pow_left₀ (show 0≤(leastExcess T k (mark k):ℝ)*log k by positivity)
    (h.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk'.le) hp.le)) d
  simp only [mul_pow] at hupp
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hs
  linarith only [mul_lt_mul_of_pos_right hs (show 0<(k:ℝ)^d by positivity),
    mul_le_mul_of_nonneg_right hlow (zero_le_one.trans (one_W k)),
    mul_le_mul_of_nonneg_left h₂ (show 0≤(leastExcess T k (mark k):ℝ)^d by positivity),hupp]


end Strip

end Levels

end ComplexGap

end Directions.Critical
