module

public import Directions.Rigidity.Trace27ClosedWindow
public import Directions.Rigidity.Mantle27Proportion

/-!
# Ordinary cuts imply all closed tests on a joint full area set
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

variable [IsFiniteMeasure σ]

theorem observed_event (μ : Measure ℂ) (o p : ℂ) (hg : MeasurableSet G) :
    seen μ univ p G = centered μ o (observed (SampleScreen.axis o p) G) := by
  have hs : Measurable (slopeOf (SampleScreen.axis o p)) := by unfold slopeOf; fun_prop
  have hu : MeasurableSet (observed (SampleScreen.axis o p) G) :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl.inter (hs hg)
  rw [seen,Measure.map_apply (rawDirection_measurable p) hg,
    Measure.restrict_apply (rawDirection_measurable p hg),
    centered,Measure.map_apply (axis_continuous o).measurable hu]
  congr 1
  ext q
  have he : slopeOf (SampleScreen.axis o p) (SampleScreen.axis o q) = rawDirection p q :=
    frame_direction o p q
  simp only [observed,mem_inter_iff,mem_preimage,sightline,mem_univ,true_and,mem_ofPred_eq,he]
  simp [SampleScreen.axis,ne_comm,and_comm]

theorem seen_bound (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ p ∂μ,seen μ univ p ≤ σ := by
  have hv : ∀ᵐ p ∂μ,controlsAt (centered μ o) σ (SampleScreen.axis o p) :=
    ae_of_ae_map (axis_continuous o).measurable.aemeasurable ho
  filter_upwards [hv] with p hp
  apply Measure.le_iff.mpr
  intro G hg
  rw [observed_event μ o p hg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (hp _ hg)

theorem closed_area (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (ho : ObservationBound (centered μ o) σ) (hg : MeasurableSet G)
    (hc : OrdinaryCuts μ σ G) (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hdj : Disjoint X Y) (hq : (q:ℝ) ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ z ∂parameterArea,z ∈ admissible G →
      encode (lineDensity σ z.1) (field (centered μ o) H z) ∈ closedPass H q X Y := by
  have hm := encode_meas ((lineDensity_measurable σ).comp measurable_fst)
    (field_meas (centered μ o) H)
  have hu : MeasurableSet {z | z ∈ admissible G →
      encode (lineDensity σ z.1) (field (centered μ o) H z) ∈ closedPass H q X Y} :=
    MeasurableSet.imp (measurable_fst hg) (hm (closedPass_closed _ _ _ _).measurableSet)
  apply (Measure.ae_prod_iff_ae_ae hu).mpr
  filter_upwards [ae_angularData (seen_bound ho),corresponds_ae hh hb ho,hc] with s h he hc'
  obtain ⟨C,𝒜,R,hd⟩ := h
  by_cases hsg : s ∈ G
  · have hz : IgnoresNull s (rowPair μ C R) := null_level hd (he hd)
    have ha : AllMasksAt μ s C R (lineDensity σ s) q := hc' hsg C 𝒜 R hd hz q hq
    exact (closed_window hh hb hd (he hd) hx hy hdj hq.1 ha).mono fun _ h _ => h
  exact ae_of_all _ fun _ h => (hsg h).elim

end LayerBridge

end Trace
end Directions
