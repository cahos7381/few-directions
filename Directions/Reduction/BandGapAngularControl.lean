module

public import Directions.Reduction.BandGapAngularActive

/-!
# Joint directional limit, pair law, and active law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- Geometric consequences of the common direction limit. The original law
controls every sample accumulation point. Its active part need only control
observers in the limiting support. -/
structure AngularControl (Q : ℕ → Finset ℂ) (μ Λ : Measure ℂ) : Prop where
  law : DirectionLaw Q Λ
  observer : ∀ p, Accumulates Q p → visible μ p ≤ Λ
  support : ∀ p ∈ live μ, visible μ p ≤ Λ
  visibleNull : ∀ p, NullSingletonClass (visible μ p)
  pairProb : IsProbabilityMeasure (pairAngles μ)
  pairNull : NullSingletonClass (pairAngles μ)
  pair : pairAngles μ ≤ Λ
  finite : IsFiniteMeasure (active μ Λ)
  unit : ∀ᵐ d ∂active μ Λ, ‖d‖ = 1
  diffuse : NullSingletonClass (active μ Λ)
  sub : active μ Λ ≤ Λ
  mass : 1 ≤ (active μ Λ).real Set.univ ∧ (active μ Λ).real Set.univ ≤ Λ.real Set.univ
  dominated : pairAngles μ ≤ active μ Λ
  ac : active μ Λ ≪ pairAngles μ
  all : ∀ p ∈ live μ, visible μ p ≤ active μ Λ

theorem angular_control [IsProbabilityMeasure μ] [NullSingletonClass μ] {B : ℝ}
    (h : Frost.Cloud atTop Q Q μ C α B) (hg : ∀ i, General (Q i))
    (hn : ∀ i, (Q i).Nonempty) (he : EmpiricalLimit Q μ)
    (hl : DirectionLaw Q Λ) (hs : ∀ p d, μ (rayLine p d) = 0) :
    AngularControl Q μ Λ := by
  have := hl.finite
  have hobs (p : ℂ) (hp : Accumulates Q p) := visible_bound h hg hl hp
  have hv (p : ℂ) (hp : p ∈ live μ) := hobs p (live_accumulates hn he hp)
  exact ⟨hl,hobs,hv,visible_diffuse hs,pair_probability,pair_diffuse hs,pair_dominated hv,
    isFiniteMeasure_of_le Λ active_le,active_unit hl.unit,active_diffuse hs,active_le,
    active_mass hv,active_pair hv,active_ac _ _,active_visibility hv⟩

end BandGap

end Directions
