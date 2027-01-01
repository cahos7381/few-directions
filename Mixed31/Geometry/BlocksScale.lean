/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksNormalize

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

theorem Estimate.scale_bound (h : Estimate d H J k e C ρ c Y)
    (hH : 0 < H) (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hy' : Y ≤ y) (hy : 0 < y) (hl : α*y^d = log k)
    (he : y*((e:ℝ)/k) ≤ Z) :
    c*(((d:ℝ)+1)*(1-(loss m C β ρ +
      (price d J H m M C α β/y + C/(ρ-β)*((m:ℝ)/y))*Z))-1) ≤
      (d:ℝ)*(y*(swell d m M-1)+(swell d m M+price d J H m M C α β)*Z) := by
  have hpr : 0 ≤ price d J H m M C α β := by
    unfold price
    rw [← mul_sub]
    exact div_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hb.le))
  have hmi : 0 ≤ C/(ρ-β) := div_nonneg hC (sub_nonneg.mpr hp.le)
  have hsw : 0 ≤ swell d m M := by unfold swell; positivity
  have h₀ := h.normalize hH hk hm hM ha hb hp hy hy' hl
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ c*((d:ℝ)+1)*(price d J H m M C α β/y + C/(ρ-β)*((m:ℝ)/y)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (d:ℝ)*(swell d m M + price d J H m M C α β) by positivity)
  have h₃ : (price d J H m M C α β/y + C/(ρ-β)*((m:ℝ)/y))*y =
      price d J H m M C α β+loss m C β ρ*(m:ℝ)^2 := by
    unfold loss
    rw [← mul_sub]
    have := sub_pos.mpr hp
    field_simp
  rw [← mul_assoc _ y, mul_assoc _ _ y, h₃] at h₁
  linarith only [h₀, h₁, h₂]


end Blocks

end Label

end ComplexGap

end Directions.Critical
