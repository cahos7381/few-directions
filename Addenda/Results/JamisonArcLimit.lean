module

public import Directions.Reduction.BandGapArcLimit

/-!
# The mass test and its stable factor bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter BandGap
open scoped Classical Topology ENNReal
variable {Q : ℕ → Finset ℂ} {Λ : Measure ℂ} {φ : ℕ → ℕ}

theorem jamison_arc_ratio (h : ArcLimit Q Λ) :
    Tendsto (fun i => directionRatio (Q i)) atTop (𝓝 (Λ.real Set.univ)) :=
  h.ratio

theorem jamison_arc_eventual (h : ArcLimit Q Λ) :
    ∀ᶠ i in atTop, directionRatio (Q i) ≤ 2 :=
  h.eventual

end Directions
