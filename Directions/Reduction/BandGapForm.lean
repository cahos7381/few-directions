module

public import Directions.Reduction.BandGapWindows

/-!
# Quadratic forms on overlapping families of complete subgraphs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {α : Type*} {A P : Finset α} {E : Finset (α × α)} {t b : ℝ} {a : ℕ}

def mass (P : Finset α) (z : α → ℝ) := ∑ p ∈ P, z p ^ 2

/-- Edges in this section are ordered, so each geometric edge weighs twice. -/
def form (E : Finset (α × α)) (z : α → ℝ) :=
  ∑ e ∈ E, (z e.1 - z e.2)^2

theorem mass_nonneg (P : Finset α) (z : α → ℝ) : 0 ≤ mass P z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem form_nonneg (E : Finset (α × α)) (z : α → ℝ) : 0 ≤ form E z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem complete (P : Finset α) (z : α → ℝ) :
    form (P ×ˢ P) z = 2 * P.card * mass P z - 2 * (∑ p ∈ P, z p)^2 := by
  unfold form mass
  rw [sum_product]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, ← sum_mul]
  ring

theorem form_bound (h : E ⊆ A ×ˢ A) (hb : 0 ≤ b)
    (hn : E.Nonempty → (A.card : ℝ) ≤ b) (z : α → ℝ) :
    form E z ≤ 2 * b * mass A z := by
  by_cases he : E.Nonempty
  · have hs : form E z ≤ form (A ×ˢ A) z :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)
    rw [complete] at hs
    linarith [mul_le_mul_of_nonneg_right (hn he) (mass_nonneg A z),
      sq_nonneg (∑ p ∈ A, z p)]
  · rw [not_nonempty_iff_eq_empty.mp he,form,sum_empty]
    exact mul_nonneg (by positivity) (mass_nonneg A z)

def under (P : Finset α) (R : α → Finset ℤ) (i : ℤ) :=
  P.filter fun x => i ∈ R x

def paired (R : α → Finset ℤ) (e : α × α) :=
  R e.1 ∩ R e.2

theorem under_edges (h : E ⊆ P ×ˢ P) (R : α → Finset ℤ) (i : ℤ) :
    under E (paired R) i ⊆ (under P R i) ×ˢ (under P R i) := by
  intro e he
  obtain ⟨he,hb⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp (h he)
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hb
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,h₃⟩,mem_filter.mpr ⟨h₂,h₄⟩⟩

theorem repeated_mass (P : Finset α) (R : α → Finset ℤ)
    (h : ∀ x ∈ P, (R x).card = a) (z : α → ℝ) :
    ∑ i ∈ P.biUnion R, mass (under P R i) z = a * mass P z := by
  unfold mass under
  rw [sum_windows P (P.biUnion R) R (fun x => z x ^ 2)
      (fun x hx _ hi => mem_biUnion.mpr ⟨x,hx,hi⟩),mul_sum]
  exact sum_congr rfl (fun x hx => by rw [h x hx])

theorem repeated_form (h : E ⊆ P ×ˢ P) (R : α → Finset ℤ)
    (hc : ∀ e ∈ E, a - 1 ≤ (paired R e).card) (ha : 0 < a) (z : α → ℝ) :
    ((a:ℝ)-1) * form E z ≤ ∑ i ∈ P.biUnion R, form (under E (paired R) i) z := by
  have hw : ∀ e ∈ E, paired R e ⊆ P.biUnion R := by
    intro e he i hi
    exact mem_biUnion.mpr ⟨e.1,(mem_product.mp (h he)).1,(mem_inter.mp hi).1⟩
  unfold form under
  rw [sum_windows E (P.biUnion R) (paired R) (fun e => (z e.1-z e.2)^2) hw,mul_sum]
  apply sum_le_sum
  intro e he
  have hle := Nat.cast_le (α:=ℝ) |>.mpr (hc e he)
  rw [Nat.cast_sub ha,Nat.cast_one] at hle
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

end BandGap

end Directions
