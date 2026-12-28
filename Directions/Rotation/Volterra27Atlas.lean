module

public import Directions.Rotation.Volterra27Sampled
public import Directions.Reduction.Trace27Conclusion

/-!
# A common full set of slopes, independent of the origin
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

open Trace.CutKernel
open Trace.Chord

variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {R s l : ℝ}

/-- This predicate is independent of the ambient planar measure. The
horizontal and vertical translations of that measure may be chosen after s. -/
def GoodSlope (Λ : Measure ℝ) (s : ℝ) : Prop :=
  DensityAt Λ s (lineDensity Λ s) ∧
  ∃ G : Set ℝ, MeasurableSet G ∧ Λ.restrict G ≪ volume ∧ (0:ℝ) ∉ G ∧
    LabelPoint Λ G (lineDensity Λ) s (lineDensity Λ s)

theorem good_slope_ae (Λ : Measure ℝ) [IsFiniteMeasure Λ] :
    ∀ᵐ s : ℝ, GoodSlope Λ s := by
  obtain ⟨G,hg,hd,hz,hn⟩ := full_ac_domain Λ
  have h₀ : ∀ᵐ s : ℝ, s ∈ G := ae_iff.mpr hn
  filter_upwards [lineDensity_ae Λ,labelPoint_ae Λ hg (lineDensity_measurable Λ),h₀]
    with s hs hl h
  exact ⟨hs,G,hg,hd,hz,hl h⟩

theorem GoodSlope.velocity [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (h : GoodSlope Λ s)
    (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (hc : CutInput ρ Λ univ R)
    (ht : OrdinarySlice ρ s 0 γ) (hm : 0 < mass γ) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧
      (69880/45961) * value γ c ≤ lineDensity Λ s := by
  obtain ⟨_,G,hg,hd,hz,hn⟩ := h
  have hc' : CutInput ρ Λ G R := hc.mono fun _ h _ => h (mem_univ _)
  have he := edge_law hr hp hv hg hd hz
  have ho := ordinary_field hr hp hc'
  obtain ⟨r,A,ha,hr',hgood⟩ := hn.choose
  have hsam := he.sampled (field_meas ρ R) hg ha.2.1 (s := s)
    (fun j z hz' => (hgood j z hz').1) hr'
  exact sampled_velocity (selected_box hp Λ _) hw (selected_ordinary ρ Λ _)
    hsam (ho.draws hr' hgood) ha hv hp ht hm

end Directions.Volterra
