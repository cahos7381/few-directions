/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.DimInverse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Dimension
open Fibres Real
variable {A : Finset ℂ} {e : ℕ} {ι : Type*} {v : ι → ℂ}

theorem translation (ha : 2 ≤ A.card) (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ Step A (4 * excess A T) t := by
  obtain ⟨p, hp, z, hz, w, hw, hd⟩ := hn
  refine ⟨bracket (chart p z) (chart p w), ?_, ?_⟩
  · rw [bracket_formula _ _ _ (he _ hz) (he _ hw)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (he _ hp)) hd)
      (mul_ne_zero (he _ hz) (he _ hw))
  · exact Step.commutator (div_ne_zero (he _ hp) (he _ hw))
      (div_ne_zero (he _ hp) (he _ hz)) (transversal_near ha he hp hz)
      (transversal_near ha he hp hw)

theorem affine_lower (hd : 1 ≤ d) (ha : 2 ≤ A.card) {t : ℂ} (ht : t ≠ 0)
    (hs : Step A (4*e) t) (hv : AlgebraicIndependent ℚ q) (hq : ∀ i, Action A e (q i)) :
    (cost d)⁻¹ * (A.card:ℝ)^d * (1 + log (1 + log (1+A.card:ℝ))) ≤
      (e:ℝ)^d * (1 + log (1+A.card:ℝ)) := by
  have ha' : A.Nonempty := card_pos.mp (by omega)
  have he := step_pos ha' ht hs
  refine inverse hd ha (by omega) ?_
  intro n hk hc
  simpa using box ha' hv hq ht hs hk hc

end Dimension

open Real

/-- A uniform lower bound for templates with independent height ratios.
The ratios can use different pairs of external points. -/
theorem independent_lower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : Finset Point} (q : Fin d → ℂ),
      (∀ z ∈ T, z.2 ≠ 0) →
      (∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0) →
      AlgebraicIndependent ℚ q →
      (∀ i, ∃ p ∈ T, ∃ z ∈ T, p.2/z.2 = q i) →
      ∀ A : Finset ℂ, 2 ≤ A.card →
        c * (A.card:ℝ)^d * (1 + log (1 + log (1+A.card:ℝ))) ≤
          (excess A T:ℝ)^d * (1 + log (1+A.card:ℝ)) := by
  refine ⟨(Dimension.cost d)⁻¹, inv_pos.mpr (Dimension.cost_pos d), ?_⟩
  intro T q he hn hv hq A ha
  obtain ⟨t, ht, hs⟩ := Dimension.translation ha he hn
  apply Dimension.affine_lower hd ha ht hs hv
  intro i
  obtain ⟨p, hp, z, hz, hi⟩ := hq i
  rw [← hi]
  exact ⟨(chart p z).2, div_ne_zero (he _ hp) (he _ hz), transversal_near ha he hp hz⟩

end ComplexGap


end Directions.Critical
