/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label
open Real
open scoped Topology
variable {d r C k e m M : ℕ} {x y z α β ρ a b p c D B t X ℓ : ℝ}

def level (k : ℕ) : ℝ := log (log k)

def scale (d k : ℕ) : ℝ := (exp (level k) / level k)^((d:ℝ)⁻¹)

def blocks (d : ℕ) (t : ℝ) (k : ℕ) : ℕ := ⌈t*scale d k⌉₊

theorem level_top : Tendsto level atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem scale_top (hd : 0 < d) : Tendsto (scale d) atTop atTop := by
  have ht : Tendsto (fun k => exp (level k) / level k) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (tendsto_exp_div_pow_atTop 1).comp level_top
  exact (tendsto_rpow_atTop (by positivity : 0 < (d:ℝ)⁻¹)).comp ht

theorem scale_pos (d : ℕ) (hℓ : 0 < level k) : 0 < scale d k :=
  rpow_pos_of_pos (by positivity) _

theorem scale_pow (hd : 0 < d) (hℓ : 0 < level k) :
    (scale d k)^d = exp (level k) / level k :=
  rpow_inv_natCast_pow (by positivity) hd.ne'

theorem scale_product (hd : 0 < d) (hk : 1 < k) (hℓ : 0 < level k) :
    (scale d k)^d * level k = log k := by
  rw [scale_pow hd hℓ, div_mul_cancel₀ _ hℓ.ne', level, exp_log]
  exact log_pos (by exact_mod_cast hk)

theorem blocks_pos (ht : 0 < t) (hx : 0 < scale d k) : 0 < blocks d t k :=
  Nat.ceil_pos.mpr (mul_pos ht hx)

theorem blocks_limit (hd : 0 < d) (ht : 0 < t) :
    Tendsto (fun k => (blocks d t k:ℝ) / scale d k) atTop (𝓝 t) :=
  (tendsto_nat_ceil_mul_div_atTop ht.le).comp (scale_top hd)

theorem deficit_limit (hd : 0 < d) (hp : p < (d:ℝ)⁻¹) :
    Tendsto (fun k => exp (p * level k) / (level k * scale d k)) atTop (𝓝 0) := by
  have hs := tendsto_exp_atBot.comp (level_top.const_mul_atTop_of_neg (sub_neg.mpr hp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [level_top.eventually_gt_atTop 0] with k hk
    have := scale_pos d hk
    exact div_nonneg (exp_pos _).le (mul_nonneg hk.le this.le)
  · filter_upwards [level_top.eventually_ge_atTop 1] with k hk
    have hℓ : 0 < level k := lt_of_lt_of_le zero_lt_one hk
    have hx := scale_pos d hℓ
    have hpow : exp ((d:ℝ)⁻¹ * level k) ≤ level k * scale d k := by
      apply (pow_le_pow_iff_left₀ (exp_pos _).le (mul_pos hℓ hx).le hd.ne').mp
      rw [← exp_natCast_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_pow,
        scale_pow hd hℓ]
      calc
        _ = (level k)^1 * (exp (level k) / level k) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) (by positivity)
    change _ ≤ exp ((p - (d:ℝ)⁻¹) * level k)
    rw [sub_mul, exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hpow

theorem price_limit (d : ℕ) (M : ℕ) (hab : a < b) :
    Tendsto (fun k => price d M (a*level k) (b*level k)) atTop (𝓝 0) := by
  simp only [price, ← sub_mul]
  exact tendsto_const_nhds.div_atTop (level_top.const_mul_atTop (sub_pos.mpr hab))

theorem miss_limit (hd : 0 < d) (C : ℕ) (ht : 0 < t)
    (hbp : b < p) (hp : p < (d:ℝ)⁻¹) :
    Tendsto (fun k => miss d C (blocks d t k) (b*level k) (p*level k) / scale d k)
      atTop (𝓝 (p*d/(p-b)*t)) := by
  have he := (deficit_limit hd hp).const_mul ((C:ℝ)/(p-b))
  have hm := (blocks_limit hd ht).const_mul (p*d/(p-b))
  rw [mul_zero] at he
  have hh := he.add hm
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [level_top.eventually_gt_atTop 0] with k hk
  have hp' := sub_pos.mpr hbp
  have hx := scale_pos d hk
  rw [miss, ← sub_mul]
  field_simp

end Label

end ComplexGap


end Directions.Critical
