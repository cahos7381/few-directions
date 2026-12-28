module

public import Directions.Rigidity.Trace27EveryWindow

/-!
# Passing from angular forms to successful rows in each intercept window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Trace Slab
open Trace.Chord CutKernel SampleScreen
open Trace.LayerBridge Filter Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

theorem jamison_layer_correspondence [IsFiniteMeasure σ] (hr : 0 ≤ H)
    (hp : HorizontalBound (centered μ o) H) (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ s,∀ {C 𝒜 R},AngularData μ s C 𝒜 R → Corresponds μ C R (edgeAt μ o H s) :=
  corresponds_ae hr hp ho

theorem jamison_layer_null (hd : AngularData μ s C 𝒜 R)
    (he : Corresponds μ C R (edgeAt μ o H s))
    (N : Set ℝ) (hn : MeasurableSet N) (hz : volume N = 0) :
    rowPair μ C R (mark (projection s ⁻¹' N)) (fun _ => 1) = 0 :=
  null_level hd he N hn hz

theorem jamison_layer_window (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hj : MeasurableSet J) (hp : volume J ≠ 0) (hl : J ⊆ certified μ o H s)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hdj : Disjoint X Y)
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hc : ProportionalCut μ s (rowPair μ C R) L r (stencil o s J X) (stencil o s J Y)) :
    ∃ t ∈ J, InBox (row μ o H s t) H ∧ OneTest (L+ε) r X Y (row μ o H s t) :=
  successful_row hh hb hd he hj hp hl hx hy hdj hr hε hc

end Directions
