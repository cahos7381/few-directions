/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLFinite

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
/-- Cost per unit relative loss, for the common threshold. -/
def price (d J H M : ℕ) (α β : ℝ) : ℝ := (J:ℝ)*(2*H*M:ℝ)^d/(β-α)

/-- Cost per unit relative loss, for missing own labels. -/
def miss (d C L m : ℕ) (β ρ : ℝ) : ℝ := (C*exp ρ+ρ*d*m*L)/(ρ-β)

theorem Estimate.normalize (h : Estimate d r C L H J k e c Y) (hr : 0 < r)
    (hH : 0 < H) (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hy : 0 < y) (hy' : Y ≤ y)
    (hl : (r:ℝ)*α*y^d = log k) :
    c*(((d:ℝ)+1)*(1-(price d J H M α β+miss d C L m β ρ)*((e:ℝ)/k))-1) ≤
      y*d*((swell d m M-1)+(swell d m M+price d J H M α β)*((e:ℝ)/k)) := by
  let u : ℝ := ((m:ℝ)*(2*H*M))^d
  let w : ℝ := ((m:ℝ)*(2*H*M)+2*H)^d
  have hu : 0 < u := by unfold u; positivity
  have hs : u*swell d m M = w := by
    unfold u swell w
    rw [← mul_pow]
    congr 1
    field_simp
  have he := h m M hm hM α β ρ y ha hb hp hy'
  have hk' : 0 < (k:ℝ) := by positivity
  have h₀ : u*k*log k/(r*α)/y^d = u*k := by rw [← hl]; field_simp
  have h₁ : u*(J:ℝ)*(2*H*M:ℝ)^d*e/(β-α) = u*price d J H M α β*e := by
    unfold price
    ring
  have h₂ : u*(C*exp ρ + ρ*d*m*L)*e/(ρ-β) = u*miss d C L m β ρ*e := by
    unfold miss
    ring
  change c*(((d:ℝ)+1)*(u*k-(u*(J:ℝ)*(2*H*M:ℝ)^d*e/(β-α) +
    u*(C*exp ρ+ρ*d*m*L)*e/(ρ-β))) - u*k*log k/(r*α)/y^d) ≤
    y*d*(w*((k:ℝ)+e)-u*k+u*(J:ℝ)*(2*H*M:ℝ)^d*e/(β-α)) at he
  rw [h₀, h₁, h₂, ← hs] at he
  apply le_of_mul_le_mul_left _ (mul_pos hu hk')
  have he' : (k:ℝ)*((e:ℝ)/k) = e := by field_simp
  linarith only [he, congrArg (fun z => c*((d:ℝ)+1)*u*
    (price d J H M α β+miss d C L m β ρ)*z) he',
    congrArg (fun z => y*d*u*(swell d m M+price d J H M α β)*z) he']

theorem Estimate.scale_bound (h : Estimate d r C L H J k e c Y) (hr : 0 < r)
    (hH : 0 < H) (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hD : 0 < D) (hc : 0 ≤ c) (hy' : Y ≤ D*X)
    (hX : 0 < X) (hl : (r:ℝ)*α*(D*X)^d = log k)
    (he : X*((e:ℝ)/k) ≤ Z) :
    c*(((d:ℝ)+1)*(1-(price d J H M α β/X+miss d C L m β ρ/X)*Z)-1) ≤
      D*d*(X*(swell d m M-1)+(swell d m M+price d J H M α β)*Z) := by
  have hpr : 0 ≤ price d J H M α β := by
    unfold price
    exact div_nonneg (by positivity) (sub_nonneg.mpr hb.le)
  have hmi : 0 ≤ miss d C L m β ρ := by
    unfold miss
    have : 0 < ρ := (ha.trans hb).trans hp
    exact div_nonneg (by positivity) (sub_nonneg.mpr hp.le)
  have hsw : 0 ≤ swell d m M := by unfold swell; positivity
  have h₀ := h.normalize hr hH hk hm hM ha hb hp (mul_pos hD hX) hy' hl
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ c*((d:ℝ)+1)*(price d J H M α β/X + miss d C L m β ρ/X) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ D*d*(swell d m M + price d J H M α β) by positivity)
  have h₃ : (price d J H M α β/X+miss d C L m β ρ/X)*X = price d J H M α β+miss d C L m β ρ := by
    rw [← add_div, div_mul_cancel₀ _ hX.ne']
  rw [← mul_assoc _ X, mul_assoc _ _ X, h₃] at h₁
  linarith only [h₀, h₁, h₂]


end Label.General

end ComplexGap


end Directions.Critical
