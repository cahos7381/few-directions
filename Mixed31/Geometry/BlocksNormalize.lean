/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksFinite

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

def price (d J H m M : ℕ) (C α β : ℝ) : ℝ :=
  (J:ℝ)*(2*H*M:ℝ)^d*C/(m*β-m*α)

def loss (m : ℕ) (C β ρ : ℝ) : ℝ :=
  C/((m:ℝ)*ρ-m*β)

theorem Estimate.normalize (h : Estimate d H J k e C ρ c Y)
    (hH : 0 < H) (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < α) (hb : α < β) (hp : β < ρ)
    (hy : 0 < y) (hy' : Y ≤ y) (hl : α*y^d = log k) :
    c*(((d:ℝ)+1)*(1-(loss m C β ρ +
      (price d J H m M C α β + loss m C β ρ * (m:ℝ)^2)*((e:ℝ)/k)))-1) ≤
      y*d*((swell d m M-1)+(swell d m M+price d J H m M C α β)*((e:ℝ)/k)) := by
  let u : ℝ := ((m:ℝ)*(2*H*M))^d
  let w : ℝ := ((m:ℝ)*(2*H*M)+2*H)^d
  have hu : 0 < u := by unfold u; positivity
  have hs : u*swell d m M = w := by
    unfold u swell w
    rw [← mul_pow]
    congr 1
    field_simp
  have he := h m M hm hM α β y ha hb hp hy'
  have hk' : 0 < (k:ℝ) := by positivity
  have h₀ : u*((m:ℝ)*k*log k)/(m*α)/y^d = u*k := by rw [← hl]; field_simp
  have h₁ : u*(J:ℝ)*(2*H*M:ℝ)^d*(C*e)/(m*β-m*α) = u*price d J H m M C α β*e := by
    unfold price
    ring
  have h₂ : u*(C*((k:ℝ)+(m:ℝ)^2*e))/(m*ρ-m*β) =
      u*loss m C β ρ*((k:ℝ)+(m:ℝ)^2*e) := by
    unfold loss
    ring
  change c*(((d:ℝ)+1)*(u*k-(u*(J:ℝ)*(2*H*M:ℝ)^d*(C*e)/(m*β-m*α) +
    u*(C*((k:ℝ)+(m:ℝ)^2*e))/(m*ρ-m*β))) - u*((m:ℝ)*k*log k)/(m*α)/y^d) ≤
    y*d*(w*((k:ℝ)+e)-u*k+u*(J:ℝ)*(2*H*M:ℝ)^d*(C*e)/(m*β-m*α)) at he
  rw [h₀, h₁, h₂, ← hs] at he
  apply le_of_mul_le_mul_left _ (mul_pos hu hk')
  have he' : (k:ℝ)*((e:ℝ)/k) = e := by field_simp
  linarith only [he, congrArg (fun z => c*((d:ℝ)+1)*u*
    (price d J H m M C α β+loss m C β ρ*(m:ℝ)^2)*z) he',
    congrArg (fun z => y*d*u*(swell d m M+price d J H m M C α β)*z) he']


end Blocks

end Label

end ComplexGap

end Directions.Critical
