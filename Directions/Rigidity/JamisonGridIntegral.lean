module

public import Directions.Rigidity.Trace27GridSign

/-!
# Uniform signed mixed derivative bound from elementary planar grid counting
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}
open Wolff.Lattice

theorem jamison_square_tiling (hf : Continuous f) (hR : 0 < R) (hs : n*h = 2*R) :
    (∫ z in Q R, f z) =
      ∫ x in (-R)..(-R+h), ∫ y in (-R)..(-R+h), box n n (sample f h x y) :=
  square_tiles hf hR hs

theorem jamison_square_signed (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hm : 0 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    (∫ z in Q R, signedMix u z) ≤ 80*R*M :=
  signed_integral hR hu hm hx hy hl

theorem jamison_square_bounds (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hm : 1 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    GridBound R M (80*R+1) u :=
  all_meshes hR hu hm hx hy hl

end Directions
