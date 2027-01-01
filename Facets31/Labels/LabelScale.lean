/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelAnalysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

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

/-- Ratio of the enlarged and original box volumes. -/
def swell (d m M : ℕ) : ℝ := (1 + 1 / ((m:ℝ)*M))^d

/-- Cost per unit relative loss, for the common threshold. -/
def price (d M : ℕ) (α β : ℝ) : ℝ := ((d:ℝ)+1)*M^d/(β-α)

/-- Cost per unit relative loss, for missing own labels. -/
def miss (d C m : ℕ) (β ρ : ℝ) : ℝ := (C*exp ρ+ρ*d*m)/(ρ-β)

theorem Estimate.normalize (h : Estimate d r C k e) (hr : 0 < r)
    (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hy : 0 < y) (hc : 0 ≤ c) (hcd : c^d * (d.factorial:ℝ) ≤ (d:ℝ)^d)
    (hl : (r:ℝ)*α*y^d = log k) :
    c*(((d:ℝ)+1)*(1-(price d M α β+miss d C m β ρ)*((e:ℝ)/k))-1) ≤
      y*d*((swell d m M-1)+(swell d m M+price d M α β)*((e:ℝ)/k)) := by
  let u : ℝ := ((m:ℝ)*M)^d
  let w : ℝ := ((m:ℝ)*M+1)^d
  have hu : 0 < u := by unfold u; positivity
  have hs : u*swell d m M = w := by
    unfold u swell w
    rw [← mul_pow, mul_add, mul_one, mul_one_div, div_self (by positivity)]
  have he := h m M hm hM α β ρ y c ha hb hp hy hc hcd
  have hk' : 0 < (k:ℝ) := by positivity
  have h₀ : u*k*log k/(r*α)/y^d = u*k := by rw [← hl]; field_simp
  have h₁ : u*((d:ℝ)+1)*M^d*e/(β-α) = u*price d M α β*e := by
    unfold price
    ring
  have h₂ : u*(C*exp ρ + ρ*d*m)*e/(ρ-β) = u*miss d C m β ρ*e := by
    unfold miss
    ring
  change c*(((d:ℝ)+1)*(u*k-(u*((d:ℝ)+1)*M^d*e/(β-α) +
    u*(C*exp ρ+ρ*d*m)*e/(ρ-β))) - u*k*log k/(r*α)/y^d) ≤
    y*d*(w*((k:ℝ)+e)-u*k+u*((d:ℝ)+1)*M^d*e/(β-α)) at he
  rw [h₀, h₁, h₂, ← hs] at he
  apply le_of_mul_le_mul_left _ (mul_pos hu hk')
  have he' : (k:ℝ)*((e:ℝ)/k) = e := by field_simp
  linarith only [he, congrArg (fun z => c*((d:ℝ)+1)*u*
    (price d M α β+miss d C m β ρ)*z) he',
    congrArg (fun z => y*d*u*(swell d m M+price d M α β)*z) he']

theorem Estimate.scale_bound (h : Estimate d r C k e) (hr : 0 < r)
    (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hD : 0 < D) (hc : 0 ≤ c) (hcd : c^d * (d.factorial:ℝ) ≤ (d:ℝ)^d)
    (hX : 0 < X) (hl : (r:ℝ)*α*(D*X)^d = log k)
    (he : X*((e:ℝ)/k) ≤ B) :
    c*(((d:ℝ)+1)*(1-(price d M α β/X+miss d C m β ρ/X)*B)-1) ≤
      D*d*(X*(swell d m M-1)+(swell d m M+price d M α β)*B) := by
  have hpr : 0 ≤ price d M α β := by
    unfold price
    exact div_nonneg (by positivity) (sub_nonneg.mpr hb.le)
  have hmi : 0 ≤ miss d C m β ρ := by
    unfold miss
    have : 0 < ρ := (ha.trans hb).trans hp
    exact div_nonneg (by positivity) (sub_nonneg.mpr hp.le)
  have hsw : 0 ≤ swell d m M := by unfold swell; positivity
  have h₀ := h.normalize hr hk hm hM ha hb hp (mul_pos hD hX) hc hcd hl
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ c*((d:ℝ)+1)*(price d M α β/X + miss d C m β ρ/X) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ D*d*(swell d m M + price d M α β) by positivity)
  have h₃ : (price d M α β/X+miss d C m β ρ/X)*X = price d M α β+miss d C m β ρ := by
    rw [← add_div, div_mul_cancel₀ _ hX.ne']
  rw [← mul_assoc _ X, mul_assoc _ _ X, h₃] at h₁
  linarith only [h₀, h₁, h₂]

end Label

end ComplexGap


end Directions.Critical
