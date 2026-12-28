module

public import Directions.Rigidity.MastBridge
public import Directions.Margin.JamisonTurnLimit

/-!
# Signed pencils and ordinary slope cuts after sifting
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Breeze

open Filter MeasureTheory Set Mantle Plex Frost Orchard Mast
open Sail Trace Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
open scoped Classical Topology
variable {μ Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {C α : ℝ}

/-- A fixed orientation avoiding a vertical atom suffices for the determinant argument. -/
theorem pencils [IsProbabilityMeasure μ] (h : Cloud atTop Q Q μ C α 512)
    (hr : ∀ᶠ i in atTop, Regular (Q i)) (hl : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) (hc : SurfaceClear μ) : PencilsAtAllScales μ Λ := by
  have := hl.finite
  intro K hK
  let W := 512*K+512+1
  have hw : 512*K+512<W := lt_add_one _
  refine ⟨W,W+1,hw,lt_add_one _,?_⟩
  intro q hq S T U hs ht hu hst hsu hM p F hf x hx t ht'
  have he := samples h (by norm_num) hl hr hn hs ht hu hst hsu
  have hx' : |x|<K-1 := abs_lt.mpr hx
  apply he.pencil hf hw ht'.1 (by linarith only [hx',ht'.2]) (mul_pos hq.1 hM)
    (by simpa using mul_lt_mul_of_pos_right hq.2 hM) hc
  exact capped_constant μ (hs.union ht).measurable (Ioo_subset_Icc_self hq)

theorem ordinary (h : Sift.Retained Q μ C α) (hl : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) (hc : SurfaceClear μ) :
    OrdinaryCuts μ (chartLaw Λ) Set.univ := by
  have := h.probability
  have := hl.finite
  have ht := pencils h.cloud (Eventually.of_forall h.regular) hl hn hc
  exact cloud_ordinary_global h.cloud (by norm_num)
    (seen_bound (Sift.retained_observation h hl.weak 0)) ht

theorem cut_input (h : Sift.Retained Q μ C α) (hl : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) (hc : SurfaceClear μ) (o : ℂ) :
    CutKernel.CutInput (centered μ o) (chartLaw Λ) Set.univ (SampleScreen.radius o) := by
  have := h.probability
  have := hl.finite
  exact ordinary_input (SampleScreen.radius_nonneg o) (Sift.retained_bound h o)
    (Sift.retained_screen h hl.weak o) (Sift.retained_observation h hl.weak o)
    MeasurableSet.univ (ordinary h hl hn hc)

end BandGap.Breeze

end Directions
