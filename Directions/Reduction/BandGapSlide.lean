module

public import Directions.Reduction.BandGapForm

/-!
# Deterministic averaging over parallel strips
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {α : Type*} {P : Finset α} {E : Finset (α × α)} {t b : ℝ} {a : ℕ}

/-- Overlap counting for an arbitrary family of integer window indices. -/
theorem overlap_bound (ha : 0 < a) (hb : 0 ≤ b) (h : E ⊆ P ×ˢ P)
    (R : α → Finset ℤ) (hR : ∀ x ∈ P, (R x).card = a)
    (hc : ∀ e ∈ E, a - 1 ≤ (paired R e).card)
    (hn : ∀ i, (under E (paired R) i).Nonempty → ((under P R i).card : ℝ) ≤ b)
    (z : α → ℝ) :
    (1 - (a:ℝ)⁻¹) * form E z ≤ 2 * b * mass P z := by
  have hs := repeated_form h R hc ha z
  have ht : ∑ i ∈ P.biUnion R, form (under E (paired R) i) z ≤
      ∑ i ∈ P.biUnion R, 2 * b * mass (under P R i) z :=
    sum_le_sum fun i _ => form_bound (under_edges h R i) hb (hn i) z
  rw [← mul_sum, repeated_mass P R hR] at ht
  have hp : (0:ℝ) < a := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hp.ne']
  exact le_trans (hs.trans ht) (le_of_eq (by ring))

/-- A strip cap whenever an edge is present suffices. The window length is
`a*t`, and all edges have projected length at most `t`. -/
theorem slide (ha : 0 < a) (ht : 0 < t) (hb : 0 ≤ b) (h : E ⊆ P ×ˢ P)
    (f : α → ℝ) (he : ∀ e ∈ E, |f e.1 - f e.2| ≤ t)
    (hn : ∀ A ⊆ P, (∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ a * t) →
      (∃ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A) → (A.card : ℝ) ≤ b)
    (z : α → ℝ) :
    (1 - (a:ℝ)⁻¹) * form E z ≤ 2 * b * mass P z := by
  let R := fun x => windows a t (f x)
  apply overlap_bound ha hb h R (fun _ _ => windows_card ..)
    (fun e hx => common_windows a ht (he e hx)) _ z
  intro i hne
  apply hn _ (filter_subset _ _)
  · intro x hx y hy
    exact window_bound ht (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · obtain ⟨e,he'⟩ := hne
    exact ⟨e,(mem_filter.mp he').1,mem_product.mp (under_edges h R i he')⟩

end BandGap

end Directions
