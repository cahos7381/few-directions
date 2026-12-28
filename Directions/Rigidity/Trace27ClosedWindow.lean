module

public import Directions.Rigidity.Trace27CodedPass

/-!
# Almost-everywhere closed tests without measurable minimizers
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}
variable {q : ℚ} {ε : ℝ}

def AllMasksAt (μ : Measure ℂ) (s C : ℝ) (R : (ℂ → ℝ) → ℂ → ℝ) (L r : ℝ) : Prop :=
  ∀ S T : Set ℂ, MeasurableSet S → MeasurableSet T → Disjoint S T →
    ProportionalCut μ s (rowPair μ C R) L r S T

theorem closed_inflated (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hdj : Disjoint X Y)
    (hr : 0 < r) (hε : 0 < ε) (hc : AllMasksAt μ s C R L r) :
    ∀ᵐ t : ℝ, encode (L+ε) (row μ o H s t) ∈ closedPass H r X Y := by
  let W := {t | encode (L+ε) (row μ o H s t) ∈ closedPass H r X Y}
  have hw : MeasurableSet W := encode_meas measurable_const (row_meas μ o H s)
    (closedPass_closed _ _ _ _).measurableSet
  let J := Wᶜ ∩ certified μ o H s
  have hj : MeasurableSet J := hw.compl.inter (certified_meas _ _ _ _)
  have hz : volume J = 0 := by
    by_contra h
    have hu := hc _ _ (stencil_meas o s hj hx) (stencil_meas o s hj hy)
      (stencil_disjoint o s J hdj)
    obtain ⟨t,ht,hb',ht'⟩ := successful_row hh hb hd he hj h inter_subset_right
      hx hy hdj hr hε hu
    exact ht.1 (closedPass_intro hb' ht')
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz,certified_ae hh hb s] with t ht hu
  exact Classical.byContradiction fun h => ht ⟨h,hu⟩

theorem closed_window (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hdj : Disjoint X Y)
    (hr : 0 < r) (hc : AllMasksAt μ s C R L r) :
    ∀ᵐ t : ℝ, encode L (row μ o H s t) ∈ closedPass H r X Y := by
  have h n := closed_inflated hh hb hd he hx hy hdj hr (precision_pos n) hc
  filter_upwards [ae_all_iff.mpr h] with t ht
  have hl : Tendsto (fun n => L + precision n) atTop (𝓝 L) := by
    simpa using precision_limit.const_add L
  exact (closedPass_closed H r X Y).mem_of_tendsto
    (hl.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall ht)

end LayerBridge

end Trace
end Directions
