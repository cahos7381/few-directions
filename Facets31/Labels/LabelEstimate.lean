/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelBoundary
public import Facets31.Labels.LabelAnalysis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)
variable {U : Finset (Grid d)} {α β ρ level : ℝ}
variable {Y c : ℝ}

include h in
theorem Frame.estimate (hd : 0<d) (hr : 0<r) : Estimate d r C A.card e := by
  intro m M hm _ α β ρ y c ha hb hρ hy hc hcd
  obtain ⟨level,hl,hu,he⟩ := h.choose hm M hr hb
  let U := box d (m*M)
  let W := box d (m*M+1)
  have h₁ := h.total_anchor hr hm ((ha.trans hb).trans hρ) hρ hu U
  have h₂ := h.mass hr ha hl U m
  have h₃ := h.boundary hd (m*M) m level hy hc hcd
  have hu' : ((m:ℝ)*M)^d = (U.card:ℝ) := by simp [U,box_card]
  have hw' : ((m:ℝ)*M+1)^d = (W.card:ℝ) := by simp [W,box_card]
  have ht : (h.target.card:ℝ) ≤ (A.card:ℝ)+e := by exact_mod_cast h.bound
  dsimp only
  rw [hu',hw']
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


end Label

end ComplexGap

end Directions.Critical
