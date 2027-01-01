/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksBoundary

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

def Estimate (d H J k e : ℕ) (C ρ c Y : ℝ) : Prop :=
  ∀ (m M : ℕ), 0<m → 0<M → ∀ (α β y : ℝ),
    0<α → α<β → β<ρ → Y≤y →
    let u : ℝ := ((m:ℝ)*((2*H)*M))^d
    let w : ℝ := ((m:ℝ)*((2*H)*M)+2*H)^d
    let R : ℝ := u*(J:ℝ)*((2*H)*M:ℝ)^d*(C*e)/(m*β-m*α)
    let F : ℝ := u*(C*((k:ℝ)+(m:ℝ)^2*e))/(m*ρ-m*β)
    c*(((d:ℝ)+1)*(u*k-(R+F)) - (u*((m:ℝ)*k*log k)/(m*α))/y^d) ≤
      y*d*(w*((k:ℝ)+e)-u*k+R)

theorem estimate (hh : ∀ m : ℕ, 0<m → Nonempty (Certificate B A e m C ρ))
    (hB : Bounded B H) (hc : 0≤c) (hY : 0<Y)
    (hiso : ∀ y, Y≤y → Label.General.Test B c y) :
    Estimate d H B.card A.card e C ρ c Y := by
  intro m M hm _ α β y ha hb hρ hy
  obtain ⟨h⟩ := hh m hm
  let P := 2*H*M
  obtain ⟨level,hl,hu,he⟩ := h.choose hm P hb
  let U := box d (m*P)
  let W := pad d (m*P) H
  have h₁ := h.anchors hm hρ hu U
  have h₂ := h.mass hm ha hl U
  have h₃ := h.boundary hB (hiso y hy) (m*P) level
  have hu' : ((m:ℝ)*((2*H)*M))^d = (U.card:ℝ) := by simp [U,P,box_card]
  have hw' : ((m:ℝ)*((2*H)*M)+2*H)^d = (W.card:ℝ) := by simp [W,P,pad_card]
  have hp' : (2*H*M:ℝ) = P := by simp [P]
  have ht : (h.target.card:ℝ) ≤ (A.card:ℝ)+e := by exact_mod_cast h.bound
  have hy' := hY.trans_le hy
  dsimp only
  rw [hu',hw',hp']
  refine le_trans ?_ (le_trans h₃ ?_)
  · apply mul_le_mul_of_nonneg_left _ hc
    apply sub_le_sub _ (div_le_div_of_nonneg_right h₂ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [U] at *
    linarith only [he,h₁]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (W.card:ℝ)*h.target.card - _ ≤ _
  have hm := mul_le_mul_of_nonneg_left ht (show 0≤(W.card:ℝ) by positivity)
  dsimp only [U] at *
  linarith only [he,hm]



end Blocks

end Label

end ComplexGap

end Directions.Critical
