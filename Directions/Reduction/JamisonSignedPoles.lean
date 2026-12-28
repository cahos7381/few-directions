module

public import Directions.Reduction.SpireTwice

/-!
# Signed Hankel determinants and the precise correction on equal-sign edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Matrix
open Wiring Polynomial Spire
variable {P A B U : Finset ℂ} {l : ℕ} {d : ℝ}

/-- The numerator matrix at a pole charges each same-sign pair at most once. -/
theorem jamison_signed_rank (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A)
    (σ ψ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    (Spire.numerator P A σ ψ Z d).rank ≤ (links A σ d).card :=
  num_rank hp hs hd σ ψ Z

/-- At nonreal parameters the corrected determinant is the restriction of an
entire function. The external field may have arbitrary complex coefficients. -/
theorem jamison_signed_poles (hp : Regular P) (hs : B ∪ U ⊆ P)
    (W : ℂ[X]) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = correction (slopeSet (B ∪ U))
        (fun d => (links (B ∪ U) (Spire.signs B) d).card) z *
        (projected P (B ∪ U) l (Spire.signs B) (external W) z + Z).det :=
  transform hp hs _ (external_entire W) Z

/-- The factor of two here converts orientation-free counts to the two
ordered-pair measures in the limiting holomorphic comparison. -/
theorem jamison_signed_measure (ha : Regular (B ∪ U)) (hu : Disjoint B U)
    (f : ℝ → ℝ) :
    2*(∑ d ∈ slopeSet (B ∪ U), ((links (B ∪ U) (Spire.signs B) d).card:ℝ)*f d) =
      (∑ e ∈ B.offDiag, f (slope e.1 e.2)) +
      (∑ e ∈ U.offDiag, f (slope e.1 e.2)) :=
  slope_mass ha hu f

end Directions
