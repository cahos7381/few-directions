module

public import Directions.Reduction.BandGapKernelPair

/-!
# Summing the discrepancy over the exact edge partition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε B : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

def groupSum (V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (ε : ℝ)
    (U : ℂ → ℂ) (w : ℂ → ℝ) : ℂ :=
  ∑ d ∈ V, ((1-ε : ℝ) : ℂ) * (∑ e ∈ E d, projectedPair (U d) w e)

theorem constant_bound {G : Finset (ℂ × ℂ)} {c : ℝ} (hg : G ⊆ P ×ˢ P) (hc : 0 ≤ c) :
    (∑ _ ∈ G, c) ≤ c*(P.card : ℝ)^2 := by
  refine (sum_le_sum_of_subset_of_nonneg hg (f := fun _ => c) (fun _ _ _ => hc)).trans ?_
  rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem long_product (P : Finset ℂ) (t : ℝ) : long P t ⊆ P ×ˢ P := by
  intro e he
  obtain ⟨⟨hp,hq,_⟩,_⟩ := mem_long.mp he
  exact mem_product.mpr ⟨hp,hq⟩

theorem long_error (h : System P V E M t (2*q) ε) (hu : Supports V U)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hdiam : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : 0 ≤ q) (hb : 0 ≤ B) :
    ‖groupSum V E ε U w - ∑ e ∈ long P t, kernelPair w e‖ ≤
      (6*q + 2*ε) * B * (P.card : ℝ)^2 := by
  refine le_trans ?_ (constant_bound (long_product P t) (by positivity : 0 ≤ (6*q+2*ε)*B))
  rw [groupSum, ← h.cover, sum_biUnion h.disjoint, sum_biUnion h.disjoint, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e hmem => ?_)
  have hlong : e ∈ long P t := h.cover ▸ mem_biUnion.mpr ⟨d,hd,hmem⟩
  obtain ⟨⟨hp,hz,_⟩,_⟩ := mem_long.mp hlong
  exact pair_error (hu d hd).1 (by rw [(hu d hd).2]; exact h.angle _ hd _ hmem)
    (hw _ hp) (hw _ hz) he he' hq (hdiam _ hp _ hz)

theorem short_error (hw : ∀ p ∈ P, |w p| ≤ 1) (ht : 0 ≤ t) :
    ‖(∑ e ∈ P ×ˢ P, kernelPair w e) - ∑ e ∈ long P t, kernelPair w e‖ ≤
      2*t * (P.card : ℝ)^2 := by
  rw [← sum_sdiff_eq_sub (long_product P t)]
  refine (norm_sum_le _ _).trans (le_trans
    (sum_le_sum fun e he => ?_) (constant_bound sdiff_subset (by positivity : 0 ≤ 2*t)))
  obtain ⟨hprod,hnot⟩ := mem_sdiff.mp he
  obtain ⟨hp,hz⟩ := mem_product.mp hprod
  have hl : ‖e.1-e.2‖ ≤ t := by
    by_contra! he
    have hn : e.1 ≠ e.2 := by
      intro eq
      rw [eq, sub_self, norm_zero] at he
      exact (not_lt_of_ge ht) he
    exact hnot (mem_long.mpr ⟨⟨hp,hz,hn⟩,he⟩)
  exact (pair_bound (hw _ hp) (hw _ hz)).trans (by gcongr)

end BandGap

end Directions
