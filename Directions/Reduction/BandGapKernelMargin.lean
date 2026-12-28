module

public import Directions.Reduction.BandGapKernelScale

/-!
# The sharp ratio suffices when the normalized limit excludes tight systems
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P A Y : Finset ℂ} {x : ℂ} {δ R B q : ℝ} {a L : ℕ}

theorem endpoint_allowance {ε m n y : ℝ} (hn : 0 ≤ n)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hy : (1-ε)*n ≤ y) (hm : m ≤ (3/2+ε)*n) :
    (2 + 12*ε)*m + y*ε - y ≤ (2 + 28*ε)*n := by
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 + 12*ε)
  have h₂ := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-ε)
  have h₃ := mul_le_mul_of_nonneg_left he' (mul_nonneg he hn)
  linarith [mul_nonneg he hn]

theorem endpoint_margin (hg : General P)
    (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A) (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hL : 0 < L) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hthin : (1 - (a:ℝ)⁻¹) * P.card ≤ Y.card)
    (hR' : R ≤ (a:ℝ)⁻¹) (hq' : q ≤ (a:ℝ)⁻¹)
    (hm : ((lines P).card : ℝ) ≤ (3/2 + (a:ℝ)⁻¹) * P.card)
    (hs : ¬ Tight P (a:ℝ)⁻¹) : q ^ (a*L) * R < 4 * δ := by
  by_contra! hsmall
  have ha' : 0 < a := by omega
  obtain ⟨V,E,M,h,hm'⟩ := geometric hg hA hY hx hk hnear hfar hdiam ha (Nat.mul_pos ha' hL)
    hR hq hstep hB hsize hsmall
  apply hs
  refine ⟨R/2, q, by positivity, by linarith, hq.le, hq', V,E,M,h, ?_⟩
  obtain ⟨hi,hii⟩ := inverse_bounds ha
  have ht : (Y.card:ℝ) * L / (↑(a*L) : ℝ) = Y.card * (a:ℝ)⁻¹ := by
    rw [Nat.cast_mul]
    field_simp
  rw [ht] at hm'
  exact le_trans (le_sub_iff_add_le.mpr hm')
    (endpoint_allowance (Nat.cast_nonneg _) hi.le hii hthin hm)

end BandGap

end Directions
