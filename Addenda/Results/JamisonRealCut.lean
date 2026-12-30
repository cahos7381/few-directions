module

public import Directions.Rigidity.Mantle27RealCut

/-!
# Compactness and the real limit of the one-sided energy bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Set Mantle
open scoped Classical Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f w : X → ℝ} {b M L : ℝ} {z e v : ℕ → X → ℝ}
  {K : X → X → ℝ} {J Q : ℕ → X → X → ℝ} {c r : ℕ → ℝ}
  {B : (X → ℝ) → (X → ℝ) → ℝ}


theorem jamison_real_cut [IsSeparable μ] (h : NearHeights μ A D b K w M J Q v e c r z L)
   (hB : CrossTests μ Q B) :
   ∃ f, Capped μ A b f ∧ heightAt μ K A D w f = M ∧ B f D+B f A-B f f ≤ L :=
  h.cut hB

end Directions
