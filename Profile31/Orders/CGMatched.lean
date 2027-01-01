/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Orders.CGDimension
public import Profile31.Laurent.CGBoxEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

open Real

/-- A uniform lower constant and a template-specific upper constant at the same scale.
The independent ratios `q` and the Laurent generators `g` need not be equal. -/
theorem dimension_matching (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : Finset Point} {p : Point} (q g : Fin d → ℂ),
      (∀ z ∈ T, z.2 ≠ 0) → p.2 ≠ 0 →
      (∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0) →
      AlgebraicIndependent ℚ q →
      (∀ i, ∃ p ∈ T, ∃ z ∈ T, p.2/z.2 = q i) →
      (∀ i, g i ≠ 0) → (∀ z ∈ T, Laurent g (p.2/z.2)) →
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
        (∀ A : Finset ℂ, A.card = k →
          c * (k:ℝ)^d * (1 + log (1 + log (1+k:ℝ))) ≤
            (excess A T:ℝ)^d * (1 + log (1+k:ℝ))) ∧
        (∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
          (excess A T:ℝ)^d * (1 + log (1+k:ℝ)) ≤
            C * (k:ℝ)^d * (1 + log (1 + log (1+k:ℝ)))) := by
  obtain ⟨c, hc, hl⟩ := independent_lower d hd
  refine ⟨c, hc, ?_⟩
  intro T p q g he hp hn hv hq hg hw
  obtain ⟨C, hC, hu⟩ := laurent_upper_at he hp hd g hg hw
  refine ⟨C, hC, fun k hk => ⟨?_, hu k hk⟩⟩
  rintro A rfl
  exact hl q he hn hv hq A hk

end ComplexGap


end Directions.Critical
