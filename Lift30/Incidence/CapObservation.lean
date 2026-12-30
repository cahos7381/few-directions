/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapEnergy
public import Directions.NearMinimum.ObservationSample

/-!
# Observation samples with distinct base points and bounded line multiplicity
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Views.Spread

/-- The first vertex distinguishes the rows. Observers avoid the base line,
but other collinearities are allowed. Only the ambient point set needs the line bound. -/
structure CapSample (P O : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri)
    (V : ℕ → Finset ℂ) (B : ℕ) : Prop where
  bound : LineBound P B
  triangles : ∀ i ∈ I, (T i).Proper P
  turns : ∀ i ∈ I, turn (T i).a (T i).b (T i).c ≠ 0
  start : Set.InjOn (fun i => (T i).a) ↑I
  sub : ∀ i ∈ I, V i ⊆ P
  observers : ∀ i ∈ I, V i ⊆ O
  sees : ∀ i ∈ I, ∀ x ∈ V i, turn (T i).a (T i).b x ≠ 0
  legal : Legal I T V

def obsThreshold (B C : ℕ) :=
  C^2*LineBound.limit B (2^21*(B+1)^3*C^30)+1

end Directions.BandGap.Lift

