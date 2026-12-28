module

public import Directions.Margin.Sift27Energy

/-!
# Charging marked rows to expanded labels with a uniform slack
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}

def count (D : Finset ℂ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) : ℝ :=
  (outerBall D q t d).card

def price (D : Finset ℂ) (a : ℕ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) :=
  count D q t d - 1 + 16 * (a:ℝ)⁻¹ * count D q t d

theorem Packing.count_two (h : Packing D T a q t) (hq : 0 < q) (hu : q ≤ 1)
    (hd : d ∈ T) : 2 ≤ count D q t d := by
  unfold count
  exact_mod_cast (h.good d hd).two.trans (card_le_card (h.inner_outer hq hu hd))

theorem price_base (D : Finset ℂ) (a : ℕ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) :
    count D q t d - 1 ≤ price D a q t d :=
  le_add_of_nonneg_right (by unfold count; positivity)

theorem Packing.price_nonneg (h : Packing D T a q t) (hq : 0 < q) (hu : q ≤ 1)
    (hd : d ∈ T) : 0 ≤ price D a q t d :=
  le_trans (by linarith [h.count_two hq hu hd]) (price_base D a q t d)

theorem budget_eq (P : Finset ℂ) (a : ℕ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) :
    budget P (t d/q) a d = (count (codes P) q t d + 1) / (1 - (a:ℝ)⁻¹) := rfl

theorem charge_pair {x e : ℝ} (hx : 2 ≤ x) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    (x+1)/(1-e) + (x-1+16*e*x) ≤ (2+19*e)*x := by
  rw [← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < 1-e)]
  have h₁ := mul_nonneg he (sub_nonneg.mpr hx)
  have h₂ := mul_nonneg (mul_nonneg he (sub_nonneg.mpr he')) (by linarith : 0 ≤ x)
  linarith

theorem price_large {x e : ℝ} (hx : 2 ≤ x) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hl : 1 ≤ 2*e*x) :
    (x+1)/(1-e) ≤ (1-e)*(x-1+16*e*x) := by
  rw [div_le_iff₀ (by linarith : 0 < 1-e)]
  have h₁ : x+1 ≤ (1-e)^2 * ((1+6*e)*(x+1)) := by
    have hk : 0 ≤ (1-e)^2*(1+6*e)-1 := by
      have hf : 0 ≤ e*(1-2*e)*(4-3*e) := by
        exact mul_nonneg (mul_nonneg he (by linarith)) (by linarith)
      linarith
    linarith [mul_nonneg hk (by linarith : 0 ≤ x+1)]
  have h₂ : (1+6*e)*(x+1) ≤ x-1+16*e*x := by
    linarith [mul_nonneg he (sub_nonneg.mpr hx)]
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1-e))]

theorem price_small {x e : ℝ} (he' : e ≤ 1/4)
    (hl : 2*e*x < 1) : (x+1)/(1-e) < x+2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 1-e)]
  linarith

end Directions.BandGap.Sift
