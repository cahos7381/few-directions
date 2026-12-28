module

public import Directions.Reduction.Trace27OffDiagonal

/-!
# Removing laws with no distinct pairs before forming mixed moments
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure ℝ} {γ : Measure ℝ} {L : ℝ}

/-- A measurable event: a law carries positive mass on distinct pairs. -/
def HasPair (γ : Measure ℝ) : Prop := 0 < (γ.prod γ) (diagonal ℝ)ᶜ

theorem measurable_hasPair [∀ ω, IsFiniteMeasure (Z ω)] (hz : Measurable Z) :
    MeasurableSet {ω | HasPair (Z ω)} :=
  measurableSet_lt measurable_const
    ((Measure.measurable_coe measurableSet_diagonal.compl).comp (measurable_square hz))

theorem product_zero_of_not_pair [IsFiniteMeasure γ] (h : ¬HasPair γ)
    {s t : Set ℝ} (ha : Apart s t) : γ.real s * γ.real t = 0 := by
  have hh : s ×ˢ t ⊆ (diagonal ℝ)ᶜ := by
    apply prod_subset_iff.mpr
    intro x hx y hy he
    obtain ⟨δ, hd, hδ⟩ := ha
    have h' := hδ x hx y hy
    change x = y at he
    rw [he, sub_self, abs_zero] at h'
    exact hd.not_ge h'
  have h' := measure_mono (μ := γ.prod γ) hh
  rw [Measure.prod_prod] at h'
  have he : γ s * γ t = 0 := nonpos_iff_eq_zero.mp (h'.trans (not_lt.mp h))
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, he, ENNReal.toReal_zero]

theorem zero_tests (L : ℝ) : IntervalTests L 0 := by
  intro a b c d _ r _
  refine ⟨0, ?_, ?_, ?_⟩ <;> simp [mass, energy]

/-- This handles both the zero law and arbitrary singleton laws. -/
def trim (Z : Ω → Measure ℝ) : Ω → Measure ℝ := {ω | HasPair (Z ω)}.indicator Z

omit [MeasurableSpace Ω] in
theorem trim_finite [∀ ω, IsFiniteMeasure (Z ω)] (ω : Ω) : IsFiniteMeasure (trim Z ω) := by
  by_cases hp : ω ∈ {ω | HasPair (Z ω)}
  · rw [trim, indicator_of_mem hp]; infer_instance
  · rw [trim, indicator_of_notMem hp]; infer_instance

theorem trim_moments [∀ ω, IsFiniteMeasure (Z ω)]
    (h : ApartMoments P Z γ) : ApartMoments P (trim Z) γ := by
  intro s t hs ht hh
  obtain ⟨hi, he⟩ := h s t hs ht hh
  have he' : (fun ω => (Z ω).real s * (Z ω).real t) =ᵐ[P]
      fun ω => (trim Z ω).real s * (trim Z ω).real t := by
    apply ae_of_all
    intro ω
    dsimp only
    by_cases hp : ω ∈ {ω | HasPair (Z ω)}
    · rw [trim, indicator_of_mem hp]
    · rw [trim, indicator_of_notMem hp, product_zero_of_not_pair hp hh]
      simp
  exact ⟨hi.congr he', (integral_congr_ae he').symm.trans he⟩

theorem trim_good
    (h : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ IntervalTests L (Z ω)) :
    ∀ᵐ ω ∂P, NullSingletonClass (trim Z ω) ∧ IntervalTests L (trim Z ω) := by
  filter_upwards [h] with ω hw
  by_cases hp : ω ∈ {ω | HasPair (Z ω)}
  · rw [trim, indicator_of_mem hp]
    exact hw hp
  · rw [trim, indicator_of_notMem hp]
    exact ⟨⟨fun _ => rfl⟩, zero_tests L⟩

theorem multipoint_contradiction [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ)
    (hZ : Measurable Z) (h : ApartMoments P Z γ)
    (ht : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ IntervalTests L (Z ω)) :
    False := by
  have : ∀ ω, IsFiniteMeasure (trim Z ω) := trim_finite
  have h' : Measurable (trim Z) := hZ.indicator (measurable_hasPair hZ)
  have hh := trim_good ht
  exact apart_contradiction hd hm hl h' (hh.mono fun _ q => q.1)
    (trim_moments h) (hh.mono fun _ q => q.2)

end Trace
end Directions
