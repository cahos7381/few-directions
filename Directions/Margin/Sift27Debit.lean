module

public import Directions.Margin.Sift27Absent

/-!
# An ordered-edge quadratic estimate with a marked-neighbor surcharge
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}

def debit (A : Finset ℂ) (z : ℂ → ℝ) (p y : ℂ) : ℝ :=
  z p ^ 2 + if y ∈ A then z p ^ 2 else 0

theorem debit_edge {z : ℂ → ℝ} (hz : ∀ p ∈ P \ A, z p = 0) (hx : x ∈ P) (hy : y ∈ P) :
    (z x - z y)^2 ≤ debit A z x y + debit A z y x := by
  by_cases hxa : x ∈ A
  · by_cases hya : y ∈ A
    · simp only [debit,ite_eq_left hxa,ite_eq_left hya]
      linarith [sq_nonneg (z x+z y)]
    · simp [debit,hxa,hya,hz y (mem_sdiff.mpr ⟨hy,hya⟩)]
  · simp [debit,hxa,hz x (mem_sdiff.mpr ⟨hx,hxa⟩)]

theorem debit_sum (P A : Finset ℂ) (E : Finset (ℂ × ℂ)) (z : ℂ → ℝ) (x : ℂ) :
    (∑ y ∈ P, if (x,y) ∈ E then debit A z x y else 0) =
      (((adjacent P E x).card:ℝ) + (marked P A E x).card) * z x ^ 2 := by
  rw [← sum_filter,← show adjacent P E x = _ from rfl]
  unfold debit
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,add_mul]
  rfl

theorem debit_bound (hsub : E ⊆ P ×ˢ P) (hsym : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    {z : ℂ → ℝ} (hz : ∀ p ∈ P \ A, z p = 0) {b : ℝ}
    (hprice : ∀ x ∈ A, ((adjacent P E x).card:ℝ) + (marked P A E x).card ≤ b) :
    form E z ≤ 2 * b * mass P z := by
  have he : (P ×ˢ P).filter (· ∈ E) = E := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  have hf : form E z = ∑ x ∈ P, ∑ y ∈ P,
      if (x,y) ∈ E then (z x - z y)^2 else 0 := by
    have h : form E z = ∑ e ∈ P ×ˢ P,
        if e ∈ E then (z e.1-z e.2)^2 else 0 := by
      rw [← sum_filter,he]; rfl
    rw [h,sum_product]
  let f := fun x y => if (x,y) ∈ E then debit A z x y else 0
  have h₁ : form E z ≤ ∑ x ∈ P, ∑ y ∈ P, (f x y + f y x) := by
    rw [hf]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases h : (x,y) ∈ E
    · simpa only [f,ite_eq_left h,ite_eq_left (hsym x y h)] using debit_edge hz hx hy
    · simp [f,h,show (y,x) ∉ E from fun he => h (hsym y x he)]
  have h₂ : (∑ x ∈ P, ∑ y ∈ P, f x y) ≤ b * mass P z := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [show (∑ y ∈ P, f x y) = _ from debit_sum P A E z x]
    by_cases h : x ∈ A
    · exact mul_le_mul_of_nonneg_right (hprice x h) (sq_nonneg _)
    · simp [hz x (mem_sdiff.mpr ⟨hx,h⟩)]
  simp_rw [sum_add_distrib] at h₁
  have h₃ : (∑ x ∈ P, ∑ y ∈ P, f y x) = ∑ x ∈ P, ∑ y ∈ P, f x y := sum_comm
  linarith

end Directions.BandGap.Sift
