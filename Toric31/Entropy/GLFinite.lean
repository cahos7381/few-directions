/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLPad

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

/-- The finite inequality after summing the weighted estimate over all tags.
The padding width is absorbed in the number of coarse blocks. -/
def Estimate (d r C L H J k e : ℕ) (c Y : ℝ) : Prop :=
  ∀ (m M : ℕ), 0 < m → 0 < M → ∀ (α β ρ y : ℝ),
    0 < α → α < β → β < ρ → Y ≤ y →
    let u : ℝ := ((m:ℝ)*((2*H)*M))^d
    let w : ℝ := ((m:ℝ)*((2*H)*M)+2*H)^d
    let R : ℝ := u*(J:ℝ)*((2*H)*M:ℝ)^d*e/(β-α)
    let F : ℝ := u*(C*exp ρ + ρ*d*m*L)*e/(ρ-β)
    c*(((d:ℝ)+1)*(u*k-(R+F)) - (u*k*log k/(r*α))/y^d) ≤
      y*d*(w*((k:ℝ)+e)-u*k+R)

variable {Y : ℝ} (h : Twisted B q v A C L e)

include h in
theorem Twisted.estimate (hr : 0 < r) (hB : Bounded B H) (hc : 0 ≤ c) (hY : 0 < Y)
    (hiso : ∀ y, Y ≤ y → Test B c y) :
    Estimate d r C L H B.card A.card e c Y := by
  intro m M hm _ α β ρ y ha hb hρ hy
  let P := 2*H*M
  obtain ⟨level,hl,hu,he⟩ := h.choose hm P hr hb
  let U := box d (m*P)
  let W := pad d (m*P) H
  have h₁ := h.total_anchor hr hm ((ha.trans hb).trans hρ) hρ hu U
  have h₂ := h.mass hr ha hl U m
  have h₃ := h.boundary hB (hiso y hy) (m*P) m level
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

end Label.General

end ComplexGap


end Directions.Critical
