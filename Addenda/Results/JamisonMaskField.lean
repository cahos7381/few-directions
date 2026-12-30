module

public import Directions.Rigidity.Mantle27Mask

/-!
# A countable family of analytic fields for every real projected mask
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Mantle

theorem jamison_mask_family {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      (∀ p ∈ S, DiskField R (polyField R p)) ∧
      ∀ (ω ν : Measure ℝ) [IsFiniteMeasure ω] [IsFiniteMeasure ν] (T L r ε : ℝ),
        T < R → (∀ᵐ x ∂(ω+ν), |x| ≤ T) → LogBound (ω+ν) L →
        r ∈ Icc (0:ℝ) 1 → ω.real univ + 2*(1-r)*ν.real univ = M →
        0 < ε → NullBound (ω+ν) ε →
          ∃ p ∈ S, ∀ f : ℝ → ℝ, Fraction ν f →
            (∫ x, f x ∂ν) = r * ν.real univ →
            Maximizes ν (externalField R p (background ω ν)) f →
            (∫ x, |f x - r| ∂ν) ≤ 5 * ε :=
  mask_projection_family hR M

end Directions
