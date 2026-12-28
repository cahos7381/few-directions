module

public import Directions.Occupancy.Conic
public import Directions.Occupancy.Count

/-!
# The counterexample to the ellipse question

The quantifiers in 'no_constant' allow an arbitrary loss C and an arbitrary
lower cutoff N. All the sets constructed here have exactly one interior point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- The inverse image of a circle under an invertible real affine map. -/
def OnEllipse (P : Finset ℂ) : Prop :=
  ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x ∈ P, ‖F x‖ = 1

theorem affine_coords (F : ℂ ≃ᵃ[ℝ] ℂ) (x : ℂ) :
    F x = x.re • F.linear 1 + x.im • F.linear I + F 0 := by
  have he := F.map_vadd (0 : ℂ) x
  change F (x + 0) = F.linear x + F 0 at he
  rw [add_zero] at he
  rw [he, ← map_smul, ← map_smul, ← map_add]
  simp only [real_smul, mul_one, re_add_im]

theorem OnEllipse.onConic {P : Finset ℂ} (h : OnEllipse P) : OnConic P := by
  obtain ⟨F, hF⟩ := h
  let u := F.linear 1
  let v := F.linear I
  let w := F 0
  refine ⟨normSq u, 2 * (u.re * v.re + u.im * v.im), normSq v,
    2 * (u.re * w.re + u.im * w.im), 2 * (v.re * w.re + v.im * w.im), normSq w - 1,
    Or.inl ?_, ?_⟩
  · rw [normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (fun hx => one_ne_zero (F.linear.injective
      (hx.trans (map_zero F.linear).symm))))
  · intro x hx
    have he : normSq (x.re • u + x.im • v + w) = 1 := by
      rw [← affine_coords, normSq_eq_norm_sq, hF x hx, one_pow]
    simp only [normSq_apply, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im] at he ⊢
    linear_combination he

/-- Exact invariants, for every odd order at least three. -/
theorem model_spec {h : ℕ} (hh : 3 ≤ h) (ho : Odd h) :
    (model h).card = 2 * h + 1 ∧ General (model h) ∧ SingleInterior (model h) 0 ∧
      (lines (model h)).card = 3 * h ∧ ¬OnConic (model h) :=
  ⟨card_model ho.pos ho, general_model ho.pos ho, singleInterior_model hh,
    card_lines_model hh ho, not_onConic_model hh ho⟩

theorem counterexamples (C N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      (lines P).card + C ≤ 2 * P.card ∧ ¬OnConic P := by
  let h := 2 * (C + N + 1) + 1
  have ho : Odd h := ⟨C + N + 1, rfl⟩
  obtain ⟨hcard, hg, hi, hd, hc⟩ := model_spec (show 3 ≤ h by unfold h; omega) ho
  exact ⟨model h, by unfold h at *; omega, hg, hi, by unfold h at *; omega, hc⟩

/-- No constant loss from twice the cardinality forces containment in an ellipse,
even after excluding all small configurations. -/
theorem no_constant :
    ¬ ∃ C N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → General P →
      (lines P).card + C ≤ 2 * P.card → OnEllipse P := by
  rintro ⟨C, N, h⟩
  obtain ⟨P, hN, hg, _, hd, hc⟩ := counterexamples C N
  exact hc (h P hN hg hd).onConic

end Directions
