/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Separate an entire Cartesian product in one complex coordinate.
Both coefficients are differences of actual elements, up to the factor two. -/

theorem distinct_pair {X : Finset ℂ} (h : 1 < X.card) : X.offDiag.Nonempty := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp h
  exact ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hn⟩⟩

theorem separate {X Y : Finset ℂ} (hx : 1 < X.card) (hy : 1 < Y.card) :
    ∃ a∈X, ∃ b∈X, ∃ u∈Y, ∃ v∈Y, Set.InjOn
    (fun p : ℂ × ℂ => (a-b)*p.2 + 2*(u-v)*p.1) (↑(X ×ˢ Y)) := by
  obtain ⟨⟨a,b⟩,hab,hs⟩ := exists_min_image X.offDiag (fun p => ‖p.1-p.2‖) (distinct_pair hx)
  obtain ⟨⟨u,v⟩,huv,ht⟩ := exists_max_image Y.offDiag (fun p => ‖p.1-p.2‖) (distinct_pair hy)
  obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hab
  obtain ⟨hu,hv,hm⟩ := mem_offDiag.mp huv
  have hp := sub_ne_zero.mpr (show a ≠ b from hn)
  have hq := sub_ne_zero.mpr (show u ≠ v from hm)
  refine ⟨a,ha,b,hb,u,hu,v,hv,?_⟩
  rintro ⟨x,y⟩ h ⟨z,w⟩ h' he
  obtain ⟨hx',hy'⟩ := mem_product.mp h
  obtain ⟨hz,hw⟩ := mem_product.mp h'
  change (a-b)*y + 2*(u-v)*x = (a-b)*w + 2*(u-v)*z at he
  by_cases h₀ : x=z
  · rw [h₀,add_left_inj] at he
    exact Prod.ext h₀ (mul_left_cancel₀ hp he)
  have h₁ : ‖a-b‖ ≤ ‖x-z‖ := hs (x,z) (mem_offDiag.mpr ⟨hx',hz,h₀⟩)
  have h₂ : ‖w-y‖ ≤ ‖u-v‖ := by
    by_cases h₃ : w=y
    · simp [h₃]
    exact ht (w,y) (mem_offDiag.mpr ⟨hw,hy',h₃⟩)
  have hk : 2*(u-v)*(x-z) = (a-b)*(w-y) := by linear_combination he
  have hh := congrArg norm hk
  rw [norm_mul,norm_mul,norm_mul] at hh
  norm_num at hh
  have h₃ : 0 < ‖a-b‖*‖u-v‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (u-v)),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg (a-b))]

end ComplexGap

end Directions.Critical
