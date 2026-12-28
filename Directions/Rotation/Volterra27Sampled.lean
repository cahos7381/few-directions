module

public import Directions.Rotation.Volterra27Velocity
public import Directions.Reduction.Trace27Samples

/-!
# Admissible velocities at an arbitrary product tangent
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

open Filter
open scoped Topology

variable {γ : Measure ℝ} {R C L : ℝ} {S : Set (Measure ℝ)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → Measure ℝ}

/-- Locate a separated rational pair without fixing the median in advance. -/
theorem anchor_any [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hb : InBox γ R) (hm : 0 < mass γ) : ∃ p : CutPair, 0 < pairMass p γ := by
  have hl := lineCDF_below hb (a := -|R|-1) (by linarith only [le_abs_self R])
  have hu := lineCDF_above hb (b := |R|) (le_abs_self R)
  have hc : mass γ/2 ∈ Icc (lineCDF γ (-|R|-1)) (lineCDF γ |R|) := by
    rw [hl,hu]
    exact ⟨(half_pos hm).le,half_le_self hm.le⟩
  obtain ⟨c,_,he⟩ := intermediate_value_Icc (by linarith only [abs_nonneg R] : -|R|-1 ≤ |R|)
    (lineCDF_cont γ).continuousOn hc
  obtain ⟨q,hq,ht⟩ := rational_above (show c < c+1 by linarith)
  have hh : lineCDF γ c < mass γ := by rw [he]; exact half_lt_self hm
  obtain ⟨j,hj⟩ := (((lineCDF_cont γ).tendsto c).comp ht).eventually (eventually_lt_nhds hh)
    |>.exists
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (hq j).1
  let w : CutPair := ⟨(p,q j),by exact_mod_cast hp'⟩
  refine ⟨w,mul_pos ?_ ?_⟩
  · change 0 < lineCDF γ p
    exact (by linarith only [he,hm] : 0 < lineCDF γ c).trans_le (lineCDF_mono γ hp.le)
  · rw [rightMass,upper_tail_eq]
    exact sub_pos.mpr hj

theorem average_velocity [IsProbabilityMeasure P] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hb : InBox γ R) (hm : 0 < mass γ) (hs : TestedBox S R C) (hw : WindowScreen S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧ (69880/45961) * value γ c ≤ L := by
  obtain ⟨w,hp⟩ := anchor_any hb hm
  obtain ⟨a,ha,ht⟩ := selected_multiple hs hw (approximates_of_average h hr w hp) hp hm
  obtain ⟨c,hc⟩ := distance_minimum hm hb.coord
  exact ⟨c,hc,at_multiple hb.coord hm hc ha ht⟩

/-- All ambient and ordinary-slice hypotheses are the existing trace
interfaces. The intercept b can vary freely with the slope s. -/
theorem sampled_velocity [IsProbabilityMeasure P] [∀ j ω, IsFiniteMeasure (Z j ω)]
    [IsFiniteMeasure γ] [NullSingletonClass γ]
    {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    {s b M : ℝ} {r : ℕ → ℝ} {A : ℕ → Set ℝ}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (ha : Trace.Chord.Sampled P Z ρ s b r A) (hr : OrdinaryRows P Z S L)
    (he : Trace.Chord.Negligible Λ r A) (hv : ObservationBound ρ Λ)
    (hp : HorizontalBound ρ R) (ht : OrdinarySlice ρ s b γ) (hm : 0 < mass γ) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧ (69880/45961) * value γ c ≤ L :=
  average_velocity (ordinary_box ht hp) hm hs (screen_of_plane hw ho)
    (ha.cut_averages ht hp hv he) hr

end Directions.Volterra
