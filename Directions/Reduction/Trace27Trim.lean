module

public import Directions.Reduction.Trace27Delete

/-!
# Mixed moments are unchanged by deleting a negligible set of labels
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ γ : Measure ℝ} {s b h d R T : ℝ}
    {U : Set (ℝ × ℝ)} {E : Set ℝ}

theorem deleted_estimate [IsFiniteMeasure ρ] (ho : ObservationBound ρ Λ)
    (hp : HorizontalBound ρ R) (ht : 1+R ≤ T) (hh : 0 < h) (hu : MeasurableSet U)
    (hd : 0 < d) (hg : Gap d U) (he : MeasurableSet E) :
    0 ≤ raw ρ s b U h - trimmed ρ s b U h E ∧
    raw ρ s b U h - trimmed ρ s b U h E ≤
      ρ.real (band s b (T*h) univ) * Λ.real E * d⁻¹ / (2*h)^2 := by
  have hf : Integrable (physical s b h U) (ρ.prod ρ) :=
    bounded_integrable (physical_measurable _ _ _ hu) (physical_nn _ _ _ _)
      (physical_le hd hg _ _ _)
  have hi : Integrable (kept s b h U E) (ρ.prod ρ) :=
    hf.indicator (measurable_direction he.compl)
  have hm := missed_meas s b h hu he
  rw [raw,trimmed,← sub_div,← integral_sub hf hi]
  constructor
  · exact div_nonneg (integral_nonneg fun p => (deleted_le hd hg s b h E p).1) (sq_nonneg _)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have ht' := integral_mono (hf.sub hi) ((integrable_const _).indicator hm)
      (fun p => (deleted_le hd hg s b h E p).2)
    rw [integral_indicator_const _ hm,smul_eq_mul] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_right (missed_bound ho hp ht hh hu hd hg he)
      (by positivity))

def Negligible (Λ : Measure ℝ) (h : ℕ → ℝ) (E : ℕ → Set ℝ) : Prop :=
  Tendsto h atTop (𝓝[>] 0) ∧ (∀ j, MeasurableSet (E j)) ∧
    Tendsto (fun j => Λ.real (E j)/(2*h j)) atTop (𝓝 0)

theorem trimmed_limit [IsFiniteMeasure ρ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hs : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    {r : ℕ → ℝ} {A : ℕ → Set ℝ} (ha : Negligible Λ r A) (hu : Test γ U) :
    Tendsto (fun j => trimmed ρ s b U (r j) (A j)) atTop (𝓝 ((γ.prod γ).real U)) := by
  obtain ⟨d,hd,hg⟩ := hu.separate
  let T := 1+|R|
  have ht : 1+R ≤ T := add_le_add le_rfl (le_abs_self _)
  have ht' : 0 < T := by unfold T; positivity
  have hm := (bandMass_limit (hs univ (Or.inl rfl))).comp ((pos_magnify ht').comp ha.1)
  have hn := (((hm.mul_const T).mul ha.2.2).mul_const d⁻¹)
  rw [mul_zero,zero_mul] at hn
  have he : Tendsto (fun j => raw ρ s b U (r j) - trimmed ρ s b U (r j) (A j))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
    · filter_upwards [ha.1.eventually eventually_mem_nhdsWithin] with j hj
      exact (deleted_estimate ho hp ht hj hu.meas hd hg (ha.2.1 j)).1
    · filter_upwards [ha.1.eventually eventually_mem_nhdsWithin] with j hj
      change 0 < r j at hj
      apply (deleted_estimate ho hp ht hj hu.meas hd hg (ha.2.1 j)).2.trans_eq
      simp only [Function.comp_apply,bandMass]
      field_simp
  have hh := ((raw_limit hs hp hu).comp ha.1).sub he
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using hh

end Chord

end Trace
end Directions
