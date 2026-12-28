module

public import Directions.Margin.Tint28Unit

/-!
# The exact real correlation identity on all incidences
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


theorem off (P A : Finset ℂ) (Z : ℂ × ℂ → ℂ) :
    ∑ e ∈ incident P A, toll A Z e = ∑ e ∈ P ×ˢ P, toll A Z e := by
  apply sum_subset
  · intro e he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨hx,hy⟩
  intro e he hn
  by_cases heq : e.1 = e.2
  · simp [toll,charge,heq]
  obtain ⟨hx,hy⟩ := mem_product.mp he
  have hh : ¬(e.1 ∈ A ∨ e.2 ∈ A) :=
    fun h => hn (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,heq⟩,h⟩)
  rw [not_or] at hh
  simp [toll,charge,shade,hh]

theorem entry (A : Finset ℂ) (hu : ∀ w, ‖Z w‖ = 1) (e : ℂ × ℂ) :
    toll A Z e = (if e.1 ∈ A then (1:ℝ) else 0) + (if e.2 ∈ A then 1 else 0) -
      2 * (if e ∈ A ×ˢ A then corr Z e else 0) := by
  rw [toll,charge,cross]
  by_cases hx : e.1 ∈ A <;> by_cases hy : e.2 ∈ A <;>
    simp [shade,corr,mem_product,hu,hx,hy]

theorem tally (hs : A ⊆ P) (hu : ∀ w, ‖Z w‖ = 1) :
    ∑ e ∈ incident P A, toll A Z e =
      2 * (P.card:ℝ)*A.card - 2 * ∑ e ∈ A ×ˢ A, corr Z e := by
  have hv : (∑ x ∈ P, if x ∈ A then (1:ℝ) else 0) = A.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  rw [off]
  simp_rw [entry A hu]
  have hcorr : (∑ i ∈ P ×ˢ P, if i ∈ A ×ˢ A then corr Z i else 0) =
      ∑ e ∈ A ×ˢ A, corr Z e := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (product_subset_product hs hs)]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,hcorr]
  rw [sum_product,sum_product,sum_comm]
  simp only [hv,sum_const,nsmul_eq_mul]
  ring

end BandGap.Tint

end Directions
