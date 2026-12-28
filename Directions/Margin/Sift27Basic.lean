module

public import Directions.Reduction.BandGapPower
public import Directions.Occupancy.ConicPull

/-!
# A direction-group estimate on a marked subset and the residual power condition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

/-- Ordered edges with at least one marked endpoint. -/
def incident (P A : Finset ℂ) : Finset (ℂ × ℂ) :=
  P.offDiag.filter fun e => e.1 ∈ A ∨ e.2 ∈ A

/-- Uniform power control on disks for the unmarked set, using the original cardinality. -/
def Power (P A : Finset ℂ) (C α : ℝ) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
    (((P \ A).filter fun p => ‖p-z‖ ≤ r).card : ℝ) ≤ max 1 (C * P.card * r ^ α)

/-- A subpartition of the ordered edges incident to A, sufficient for the weak limit. -/
structure Groups (P A V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (M : ℂ → ℝ)
    (δ : ℝ) : Prop where
  labels : V ⊆ codes P
  disjoint : (V : Set ℂ).PairwiseDisjoint E
  subset : ∀ d ∈ V, E d ⊆ incident P A
  loss : ((incident P A \ V.biUnion E).card : ℝ) ≤ δ * (P.card : ℝ)^2
  angle : ∀ d ∈ V, ∀ e ∈ E d, dist d (code (e.1 - e.2)) ≤ δ
  nonneg : ∀ d ∈ V, 0 ≤ M d
  budget : (∑ d ∈ V, M d) ≤ 2 * ((lines P).card : ℝ) - (2 - δ) * P.card
  bound : ∀ d ∈ V, ∀ z : ℂ → ℝ, (∀ p ∈ P \ A, z p = 0) →
    form (E d) z ≤ 2 * M d * mass P z

/-- An effective direction budget for the marked rows. -/
def Grouped (P A : Finset ℂ) (δ : ℝ) : Prop :=
  ∃ V E M, Groups P A V E M δ

/-- A moving quadratic curve can capture only a small proportion of the sample,
even after perturbing every point by a distance at most ρ. -/
def CurveSparse (P : Finset ℂ) (ρ η : ℝ) : Prop :=
  ∀ A ⊆ P, ∀ h : ℂ → ℂ, (∀ p ∈ A, ‖h p-p‖ ≤ ρ) →
    ∀ a b c d e f : ℝ, (∃ z, quadValue a b c d e f z ≠ 0) →
      (∀ p ∈ A, quadValue a b c d e f (h p) = 0) → (A.card : ℝ) ≤ η * P.card

end Directions.BandGap.Sift
