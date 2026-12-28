module

public import Directions.Margin.Tint28Move

/-!
# An explicit correlation bound for arbitrary unit-colour tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}


theorem grouped_cost (h : Groups P A V E M δ) (hs : A ⊆ P)
    (hu : ∀ w, ‖Z w‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B)
    (ha : Approx Z B δ ε) (he : 0 ≤ ε) :
    ∑ p ∈ V.biUnion E, toll A Z p ≤
      2 * (2*((lines P).card:ℝ) - (2-δ)*P.card) * A.card + ε * (P.card:ℝ)^2 := by
  have hv : V.biUnion E ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨d,hd,he⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp (h.subset d hd he)).1
    exact mem_product.mpr ⟨hx,hy⟩
  have hn : ((V.biUnion E).card:ℝ) ≤ (P.card:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (card_le_card hv).trans_eq (card_product P P)
  calc
    _ = ∑ d ∈ V, ∑ p ∈ E d, toll A Z p := sum_biUnion h.disjoint
    _ ≤ ∑ d ∈ V, ∑ p ∈ E d, (charge A Z d p + ε) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ hp => cost_step h hu hb ha he hd hp
    _ = (∑ d ∈ V, ∑ p ∈ E d, charge A Z d p) + ε * (V.biUnion E).card := by
      simp only [sum_add_distrib]
      rw [←sum_biUnion h.disjoint,sum_const,nsmul_eq_mul,mul_comm _ ε]
    _ ≤ _ := add_le_add (fixed_total h hs hu) (mul_le_mul_of_nonneg_left hn he)

theorem lost_cost (h : Groups P A V E M δ) (hu : ∀ w, ‖Z w‖ = 1) :
    ∑ p ∈ incident P A \ V.biUnion E, toll A Z p ≤ 4 * (δ * (P.card:ℝ)^2) := by
  apply (sum_le_card_nsmul _ _ 4 (fun p _ => charge_four A hu _ p)).trans
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h.loss (by norm_num)

theorem budget (h : Grouped P A δ) (hs : A ⊆ P)
    (hu : ∀ w, ‖Z w‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B)
    (ha : Approx Z B δ ε) (he : 0 ≤ ε) (hm : ((lines P).card:ℝ) ≤ c * P.card) :
    -(∑ e ∈ A ×ˢ A, corr Z e) ≤ (2*c-3+δ) * P.card * A.card +
      (ε/2 + 2*δ) * (P.card:ℝ)^2 := by
  obtain ⟨V,E,M,h⟩ := h
  have hcov : V.biUnion E ⊆ incident P A := by
    intro e he
    obtain ⟨d,hd,hp⟩ := mem_biUnion.mp he
    exact h.subset d hd hp
  have hl := add_le_add (lost_cost h hu) (grouped_cost h hs hu hb ha he)
  rw [sum_sdiff hcov,tally hs hu] at hl
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) A.card)]

end BandGap.Tint

end Directions
