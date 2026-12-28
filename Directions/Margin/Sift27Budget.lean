module

public import Directions.Margin.Sift27Price

/-!
# The simultaneous direction budget for all marked rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}

theorem Packing.charge (h : Packing (codes P) T a q t) (ha : 2 ≤ a)
    (hq : 0 < q) (hu : q ≤ 1) :
    (∑ d ∈ roster (codes P) T t, fee P T q t a d) +
    (∑ d ∈ T, price (codes P) a q t d) ≤
      (2 + 31*(a:ℝ)⁻¹) * (lines P).card := by
  obtain ⟨he,he'⟩ := inverse_bounds ha
  have hk : (∑ d ∈ T, budget P (t d/q) a d) +
      (∑ d ∈ T, price (codes P) a q t d) ≤
      (2 + 19*(a:ℝ)⁻¹) * ∑ d ∈ T, count (codes P) q t d := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro d hd
    exact charge_pair (h.count_two hq hu hd) he.le he'
  have hu' : (∑ d ∈ T, count (codes P) q t d) ≤
      (1 + (a:ℝ)⁻¹) * (busy (codes P) T t).card := h.total
  have hb : ((busy (codes P) T t).card:ℝ) ≤ (codes P).card :=
    Nat.cast_le.mpr (card_le_card (busy_sub ..))
  have hgain : (2 + 19*(a:ℝ)⁻¹) * (1 + (a:ℝ)⁻¹) ≤ 2 + 31*(a:ℝ)⁻¹ := by
    nlinarith
  rw [h.sum_fee,card_lines]
  linarith [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2+19*(a:ℝ)⁻¹),
    mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg (α:=ℝ) (busy (codes P) T t).card),
    mul_le_mul_of_nonneg_left hb he.le]

theorem scalar_margin {e x y : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hx : 0 ≤ x) (hx' : x ≤ e) (hy : 0 ≤ y) (hy' : y ≤ e) :
    4 - 12*e ≤ (1-e) * (1-x) * (4-y) := by
  have h₁ : 1-2*e ≤ (1-e)*(1-x) := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 4-y)
  nlinarith

theorem Packing.allowance (h : Packing (codes P) T a q t)
    (hg : General P) (hn : Isotropic P) (hp : P.Nonempty)
    (hm : (lines P).card ≤ 2 * P.card)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q) (hu : q ≤ 1)
    (hdiam : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B)
    (hw : 4 * a * a * (q * B) ≤ R)
    (hc : q^2 ≤ (a:ℝ)⁻¹) (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹) :
    (∑ d ∈ T, price (codes P) a q t d) ≤
      2 * ((lines P).card : ℝ) - (2 - 68 * (a:ℝ)⁻¹) * P.card := by
  obtain ⟨he,he'⟩ := inverse_bounds ha
  have hs := h.system hg ha hR hq hdiam hw
  have hl := scalar hn hp hs (by positivity) (hc.trans (by linarith)) (by linarith) le_rfl
  have hm' : ((lines P).card : ℝ) ≤ 2 * P.card := by exact_mod_cast hm
  have hl' := scalar_margin he.le he' (sq_nonneg q) hc (sq_nonneg (R/2)) hcut
  linarith [h.charge ha hq hu,
    mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) P.card),
    mul_le_mul_of_nonneg_left hm' he.le]

end Directions.BandGap.Sift
