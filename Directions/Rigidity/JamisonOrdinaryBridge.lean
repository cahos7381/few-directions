module

public import Directions.Rigidity.Trace27OrdinarySharp

/-!
# Simultaneous row tests and the reduction to a family of analytic pencils
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Trace Slab
open Trace.Chord CutKernel SampleScreen Trace.LayerBridge BandGap Mantle
open scoped Topology Classical
variable {μ Λ : Measure ℂ} {σ : Measure ℝ} {G : Set ℝ} {o : ℂ} {H : ℝ}
    {Q : ℕ → Finset ℂ} {C α : ℝ}

theorem jamison_ordinary_input [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hw : PlaneScreen (centered μ o) σ) (ho : ObservationBound (centered μ o) σ)
    (hg : MeasurableSet G) (hc : OrdinaryCuts μ σ G) :
    CutInput (centered μ o) σ G H :=
  ordinary_input hh hb hw ho hg hc

theorem jamison_pencils_ordinary (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (ht : PencilsAtAllScales μ Λ) : OrdinaryCuts μ (chartLaw Λ) univ :=
  pencils_ordinary h hd ht

theorem jamison_pencils_bridge
    (hc : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ →
        Canopy.Clear ν ∧ PencilsAtAllScales ν Γ) :
    ∃ N, Jet.rigid_above N :=
  pencils_bridge hc

end Directions
