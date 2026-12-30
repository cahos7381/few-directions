module

public import Directions.Reduction.Trace27Incident

/-!
# Canonical ordinary layers, projection integrals and singularity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Trace Slab Trace.Chord Trace.CutKernel
open scoped Classical Topology ENNReal

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
    {G X : Set ℝ} {R : ℝ} {F : ℝ × ℝ → ENNReal}

theorem jamison_column_projection [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hp : HorizontalBound ρ R)
    (s : ℝ) (hx : MeasurableSet X) (hf : Measurable F) :
    (∫⁻ p in intercept s ⁻¹' good ρ R s,F (incident s p) ∂column ρ X) =
      ∫⁻ t : ℝ,∫⁻ x in X,F (t,x) ∂field ρ R (s,t) :=
  column_projection hr hp s hx hf

theorem jamison_trace_field [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (hg : MeasurableSet G) (he : EdgeLaw ρ (field ρ R) G)
    (ht : CutInput ρ Λ G R) (ha : RadialBound ρ Λ) :
    Λ.restrict G ⟂ₘ volume :=
  radial_singularity hr hp hw hv h₀ hm hg (field_meas ρ R) he (ordinary_field hr hp ht) ha

end Directions
