module

public import Directions.Rigidity.Mantle27BoxBridge
public import Directions.Rigidity.Trace27EntropySmall

/-!
# Vanishing of the small-gradient mass from uniform grid bounds on strict perturbations
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

theorem strict_box_of_grid (hR : 0 < R)
    (hg : ∀ u : ℂ → ℝ, ContDiff ℝ 2 u → (∀ z ∈ Q (R+2), 0 < lap u z) →
      (∀ z ∈ Q (R+2), |dx u z| ≤ M) → (∀ z ∈ Q (R+2), |dy u z| ≤ M) →
      GridBound R M C u) : StrictBoxMass R M := by
  intro δ hδ
  obtain ⟨t,ht,hs⟩ := grid_vanish R M C hR hδ
  refine ⟨t,ht,?_⟩
  intro u hu hl hx hy
  exact hs u hu (fun z hz => hx z (box_subset_plus_two R hz))
    (fun z hz => hy z (box_subset_plus_two R hz))
    (fun z hz => (hl z (box_subset_plus_two R hz)).le) (hg u hu hl hx hy)

theorem weak_box_of_grid (hR : 0 < R)
    (hg : ∀ u : ℂ → ℝ, ContDiff ℝ 2 u → (∀ z ∈ Q (R+2), 0 < lap u z) →
      (∀ z ∈ Q (R+2), |dx u z| ≤ M+1) → (∀ z ∈ Q (R+2), |dy u z| ≤ M+1) →
      GridBound R (M+1) C u) : WeakBoxMass R M :=
  (strict_box_of_grid hR hg).weak

end Directions.Wolff
