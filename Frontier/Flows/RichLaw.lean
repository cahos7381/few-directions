/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichPhysical

/-!
# Stationary affine rigidity with unbounded physical crossings
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A physical row permits several simultaneous partners. Its finite
readbacks have no prescribed upper bound on line lengths. -/
structure PhysicalLaw (μ : Measure Ω) (g : Ω → ℤ → ℤ → ℤ) : Prop where
  measurable : ∀ i j k, MeasurableSet {x | common (g x) i j k}
  shift : ∀ t : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ x ∂μ, ∀ i j k, common (g (T x)) i j k ↔ common (g x) (t+i) (t+j) (t+k)
  finite : ∀ᵐ x ∂μ, FiniteClasses (common (g x))
  read : ∀ᵐ x ∂μ, Physical (g x)

theorem PhysicalLaw.plots {g : Ω → ℤ → ℤ → ℤ} (h : PhysicalLaw μ g) :
    ∀ᵐ x ∂μ, Plots (g x) := by
  filter_upwards [h.read,tight_classes (R:=fun x => common (g x))
    h.measurable h.shift h.finite] with x hr ht
  exact hr.plots ht

theorem PhysicalLaw.straight {g : Ω → ℤ → ℤ → ℤ} {v u τ z c : Ω → ℤ → ℝ}
    (h : PhysicalLaw μ g)
    (hv : ∀ᵐ x ∂μ, Injective (v x)) (hu : ∀ᵐ x ∂μ, UnitGrowth (u x))
    (he : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → u x j-u x i = τ x (g x i j)*(v x j-v x i))
    (hz : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → z x j-z x i = c x (g x i j)*(v x j-v x i))
    (hb : ∀ᵐ x ∂μ, ∃ M : ℝ, ∀ i, |z x i| ≤ M)
    (ht : ClockLaw μ τ c)
    (hm : ∀ i, Measurable (fun x => marks (v x) (z x) i))
    (hs : ∀ t : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ x ∂μ, ∀ i, marks (v (T x)) (z (T x)) i = marks (v x) (z x) (t+i)) :
    ∀ᵐ x ∂μ, Straight (v x) (z x) := by
  filter_upwards [hv,hu,ht.growth,he,hz,hb,ht.routine,h.plots,
    returns (p := fun x => marks (v x) (z x)) hm hs] with x hi h₁ h₂ he hz hb hr hp hh
  exact LiftRow.straight (g:=g x) (u:=u x) (τ:=τ x) (c:=c x)
    ⟨hi,h₁,h₂,he,hz,hb,hr,hp⟩ hh

end Directions.BandGap.Lift.Rich
