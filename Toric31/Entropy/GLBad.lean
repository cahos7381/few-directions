/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable {J : ℕ} {Y Z : ℝ}
theorem price_limit (d J H M : ℕ) (hab : a < b) :
    Tendsto (fun k => price d J H M (a*level k) (b*level k)) atTop (𝓝 0) := by
  simp only [price, ← sub_mul]
  exact tendsto_const_nhds.div_atTop (level_top.const_mul_atTop (sub_pos.mpr hab))

theorem miss_limit (hd : 0 < d) (C L : ℕ) (ht : 0 < t)
    (hbp : b < p) (hp : p < (d:ℝ)⁻¹) :
    Tendsto (fun k => miss d C L (blocks d t k) (b*level k) (p*level k) / scale d k)
      atTop (𝓝 (p*d*L/(p-b)*t)) := by
  have he := (deficit_limit hd hp).const_mul ((C:ℝ)/(p-b))
  have hm := (blocks_limit hd ht).const_mul (p*d*L/(p-b))
  rw [mul_zero] at he
  have hh := he.add hm
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [level_top.eventually_gt_atTop 0] with k hk
  have hp' := sub_pos.mpr hbp
  have hx := scale_pos d hk
  rw [miss, ← sub_mul]
  field_simp

/-- A bad value of the loss, at the fixed simplex scale. -/
def Low (d r C L H J : ℕ) (c Y Z : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ e : ℕ, Estimate d r C L H J k e c Y ∧ scale d k * ((e:ℝ)/k) ≤ Z

theorem Low.bound (hlow : Low d r C L H J c Y Z)
    (hd : 0 < d) (hr : 0 < r) (ha : 0 < a) (hab : a < b) (hbp : b < p)
    (hp : p < (d:ℝ)⁻¹) (hc : 0 ≤ c) (hH : 0 < H)
    (hD : 0 < D) (hD' : (r:ℝ)*a*D^d = 1) (ht : 0 < t) (hM : 0 < M) :
    c*(((d:ℝ)+1)*(1-p*d*L/(p-b)*t*Z)-1) ≤ D*d*(d/(t*M)+Z) := by
  obtain ⟨hs, hs'⟩ := swell_limits hd hM ht
  have hpr := price_limit d J H M hab
  have hpr' := hpr.div_atTop (scale_top hd)
  have hm := miss_limit hd C L ht hbp hp
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub ((hpr'.add hm).mul_const Z))
  have hleft := (((h₁.const_mul ((d:ℝ)+1)).sub_const 1).const_mul c)
  have hright := (hs'.add ((hs.add hpr).mul_const Z)).const_mul (D*d)
  rw [zero_add] at hleft
  rw [add_zero, one_mul] at hright
  apply le_of_tendsto_of_tendsto_of_frequently hleft hright
  unfold Low at hlow
  have hy := ((scale_top hd).const_mul_atTop hD).eventually_ge_atTop Y
  apply (((hlow.and_eventually (level_top.eventually_gt_atTop 0)).and_eventually
    (eventually_gt_atTop 1)).and_eventually hy).mono
  rintro k ⟨⟨⟨⟨e, he, hb⟩, hℓ⟩, hk⟩, hY⟩
  have hx := scale_pos d hℓ
  have hprod : (r:ℝ)*(a*level k)*(D*scale d k)^d = log k := by
    calc
      _ = r*a*D^d * ((scale d k)^d * level k) := by rw [mul_pow]; ring
      _ = _ := by rw [hD', one_mul, scale_product hd hk hℓ]
  exact he.scale_bound hr hH (by omega) (blocks_pos ht hx) hM (mul_pos ha hℓ)
    (mul_lt_mul_of_pos_right hab hℓ) (mul_lt_mul_of_pos_right hbp hℓ)
    hD hc hY hx hprod hb


end Label.General

end ComplexGap


end Directions.Critical
