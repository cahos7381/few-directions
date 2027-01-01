/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksLimits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

theorem price_limit (hd : 0 < d) (ha : 0 < α) (ht : 0 < t)
    (hab : α < β) (J H M : ℕ) (C : ℝ) :
    Tendsto (fun k => price d J H (blocks d α t k) M C α β) atTop (𝓝 0) := by
  simp only [price, ← mul_sub]
  exact tendsto_const_nhds.div_atTop ((blocks_top hd ha ht).atTop_mul_const (sub_pos.mpr hab))

theorem loss_limit (hd : 0 < d) (ha : 0 < α) (ht : 0 < t)
    (hbp : β < ρ) (C : ℝ) :
    Tendsto (fun k => loss (blocks d α t k) C β ρ) atTop (𝓝 0) := by
  simp only [loss, ← mul_sub]
  exact tendsto_const_nhds.div_atTop ((blocks_top hd ha ht).atTop_mul_const (sub_pos.mpr hbp))

def Low (d H J : ℕ) (C ρ c Y α Z : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ e : ℕ, Estimate d H J k e C ρ c Y ∧ scale d α k*((e:ℝ)/k) ≤ Z

theorem Low.bound (hlow : Low d H J C ρ c Y α Z)
    (hd : 0 < d) (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hH : 0 < H) (ht : 0 < t) (hM : 0 < M) :
    c*(((d:ℝ)+1)*(1-C/(ρ-β)*t*Z)-1) ≤ (d:ℝ)*(d/(t*M)+Z) := by
  obtain ⟨hs, hs'⟩ := swell_limits hd ha hM ht
  have hpr := price_limit hd ha ht hb J H M C
  have hpr' := hpr.div_atTop (scale_top hd ha)
  have hm := (blocks_limit hd ha ht).const_mul (C/(ρ-β))
  have h₀ := (loss_limit hd ha ht hp C).add ((hpr'.add hm).mul_const Z)
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).const_mul ((d:ℝ)+1)
  have hleft := (h₁.sub_const 1).const_mul c
  have hright := (hs'.add ((hs.add hpr).mul_const Z)).const_mul (d:ℝ)
  simp only [zero_add] at hleft
  rw [add_zero, one_mul] at hright
  apply le_of_tendsto_of_tendsto_of_frequently hleft hright
  unfold Low at hlow
  have hy := (scale_top hd ha).eventually_ge_atTop Y
  apply ((hlow.and_eventually (eventually_gt_atTop 1)).and_eventually hy).mono
  rintro k ⟨⟨⟨e, he, hb'⟩, hk⟩, hY⟩
  have hx := scale_pos d ha hk
  have hprod : α*(scale d α k)^d = log k := by
    rw [scale_pow hd ha hk, mul_div_cancel₀ _ ha.ne']
  exact he.scale_bound hH (by omega) (blocks_pos ht hx) hM ha hb hp hC hc hY hx hprod hb'


end Blocks

end Label

end ComplexGap

end Directions.Critical
