module

public import Directions.Reduction.Trace27WedgeLimit

/-!
# Domination by closed-ball comparisons at all slopes
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap Metric
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {o : ℂ} {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
    {p : ℝ × ℝ} {s w : ℝ}

theorem NoLines.not_vertical (hn : NoLines ρ) (p : ℝ × ℝ) : ∀ᵐ q ∂ρ, q.1 ≠ p.1 :=
  measure_eq_zero_iff_ae_notMem.mp (hn.vertical p.1)

theorem NoLines.not_slope (hn : NoLines ρ) (p : ℝ × ℝ) (s : ℝ) :
    ∀ᵐ q ∂ρ, slopeOf p q ≠ s := by
  filter_upwards [hn.not_vertical p,
    measure_eq_zero_iff_ae_notMem.mp (hn.oblique s (intercept s p))] with q he ht
  intro h
  have hi := slopeOf_sub (p := q) (r := p) he s
  rw [h,sub_self] at hi
  exact ht (sub_eq_zero.mp ((div_eq_zero_iff.mp hi.symm).resolve_right (sub_ne_zero.mpr he)))

theorem wedge_of_slope {q : ℝ × ℝ} (he : q.1 ≠ p.1)
    (h : slopeOf p q ∈ Ioo (s-w) (s+w)) : (p,q) ∈ wedge s w := by
  have ht : |slopeOf p q - s| < w := by
    exact abs_lt.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  rw [slopeOf_sub he,abs_div,div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))] at ht
  rw [abs_sub_comm,abs_sub_comm q.1] at ht
  exact ht

theorem ball_le_section (hn : NoLines ρ) (p : ℝ × ℝ) (s w : ℝ) :
    ρ.map (slopeOf p) (closedBall s w) ≤ ρ (Prod.mk p ⁻¹' wedge s w) := by
  rw [Measure.map_apply (CutKernel.slope_meas _) isClosed_closedBall.measurableSet,
    Real.closedBall_eq_Icc]
  apply measure_mono_ae
  filter_upwards [hn.not_vertical p, hn.not_slope p (s-w),hn.not_slope p (s+w)] with q he ha hb
  intro hq
  exact wedge_of_slope he ⟨lt_of_le_of_ne hq.1 ha.symm,lt_of_le_of_ne hq.2 hb⟩

theorem measure_le_of_balls {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s w : ℝ, 0 < w → μ (closedBall s w) ≤ ν (closedBall s w)) : μ ≤ ν := by
  let η := μ+ν
  have hu : μ ≪ η := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hv : ν ≪ η := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have he : μ.rnDeriv η ≤ᵐ[η] ν.rnDeriv η := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ η,Besicovitch.ae_tendsto_rnDeriv ν η]
      with s ha hb
    apply le_of_tendsto_of_tendsto ha hb
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    exact ENNReal.div_le_div_right (h s w hw) _
  have ha := μ.haveLebesgueDecomposition_add η
  have hb := ν.haveLebesgueDecomposition_add η
  rw [Measure.singularPart_eq_zero_of_ac hu,zero_add] at ha
  rw [Measure.singularPart_eq_zero_of_ac hv,zero_add] at hb
  exact ha.trans_le ((withDensity_mono he).trans_eq hb.symm)

theorem support_controls [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hp : ∀ i, (P i).Nonempty)
    (hs : Sequence P) (hl : LabelUpper P Λ)
    (ht : MaskLimit planeMasks (sampleLaw o hp) atTop ρ)
    (hn : NoLines ρ) (hpos : PositivePoint ρ p) : ρ.map (slopeOf p) ≤ Λ := by
  apply measure_le_of_balls
  intro s w hw
  apply (ball_le_section hn p s w).trans
  rw [Real.closedBall_eq_Icc]
  exact wedge_section hp hs hl ht hpos s hw

theorem sample_observation [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hp : ∀ i, (P i).Nonempty)
    (hs : Sequence P) (hl : LabelUpper P Λ)
    (ht : MaskLimit planeMasks (sampleLaw o hp) atTop ρ)
    (hn : NoLines ρ) : ObservationBound ρ Λ := by
  filter_upwards [positive_ae ρ] with p hpos
  intro W hw
  have he := support_controls hp hs hl ht hn hpos W
  rw [Measure.map_apply (CutKernel.slope_meas _) hw] at he
  exact ENNReal.toReal_mono (measure_lt_top _ _).ne
    ((measure_mono (show observed p W ⊆ slopeOf p ⁻¹' W from fun _ h => h.2)).trans he)

end SampleScreen

end Trace
end Directions
