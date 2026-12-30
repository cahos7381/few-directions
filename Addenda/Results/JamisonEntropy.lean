module

public import Directions.Rigidity.Trace27EntropySmall
public import Directions.Rigidity.JamisonGridIntegral

/-!
# A uniform entropy lower bound from the grid estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}
variable {δ ε : ℝ}

theorem jamison_entropy_strict (hu : ContDiff ℝ 2 u) (hR : 0 < R) (hM : 1 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) (hε : 0 < ε) :
    -entropyCap R M (80*R+1) ≤ ∫ z in Q R,density ε u z := by
  have hs : Q R ⊆ Q (R+2) := fun _ hz =>
    ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  exact (Lattice.all_meshes hR hu hM hx hy hl).entropy hu hR (fun z hz => hx z (hs hz))
    (fun z hz => hy z (hs hz)) (fun z hz => (hl z (hs hz)).le) hε

theorem jamison_grid_entropy (h : GridBound R M C u)
    (hu : ContDiff ℝ 2 u) (hR : 0 < R)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M)
    (hl : ∀ z ∈ Q R,0 ≤ lap u z) (hε : 0 < ε) :
    -entropyCap R M C ≤ ∫ z in Q R,density ε u z :=
  h.entropy hu hR hx hy hl hε

theorem jamison_small_gradient (R M C : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ u : ℂ → ℝ, ContDiff ℝ 2 u →
      (∀ z ∈ Q R, |dx u z| ≤ M) → (∀ z ∈ Q R, |dy u z| ≤ M) →
      (∀ z ∈ Q R,0 ≤ lap u z) → GridBound R M C u →
      ∀ S : Set ℂ,MeasurableSet S → S ⊆ Q R →
        (∀ z ∈ S, |dx u z| ≤ ε) → (∀ z ∈ S, |dy u z| ≤ ε) →
        (∫ z in S,lap u z) < δ :=
  grid_vanish R M C hR hδ

end Directions
