module

public import Directions.Rigidity.Mantle27BoxWitness
public import Addenda.Results.JamisonEntropy

/-!
# Uniform decay of small-gradient Laplacian mass on a square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}
variable {δ : ℝ}

theorem jamison_box_mass (hR : 0 < R) (hM : 0 < M) : WeakBoxMass R M :=
  weak_box_of_grid (C:=80*R+1) hR
    (fun _ hu hl hx hy => Lattice.all_meshes hR hu (by linarith only [hM]) hx hy hl)

theorem jamison_laplacian_vanish (hR : 0 < R) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℂ → ℝ, ContDiff ℝ 2 u → (∀ z ∈ Q (R+2), 0 ≤ lap u z) →
      (∀ z ∈ Q (R+2), |dx u z| ≤ M) → (∀ z ∈ Q (R+2), |dy u z| ≤ M) →
      (∫ z in Q R ∩ {z | |dx u z| < t ∧ |dy u z| < t}, lap u z) < δ :=
  jamison_box_mass hR hM δ hδ

end Directions
