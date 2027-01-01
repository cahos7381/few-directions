/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitPacket

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average


namespace Empirical
open scoped ENNReal

variable {I X : Type*} [MeasurableSpace X] {s : Finset I} {hs : s.Nonempty} {v : I → X}

theorem card (s : Finset I) (hs : s.Nonempty) (v : I → X) {U : Set X}
    (hU : MeasurableSet U) :
    (sample s hs v : Measure X).real U =
      ((s.filter fun i => v i ∈ U).card : ℝ) / s.card := by
  change ((((s.card:ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i)) U)).toReal = _
  rw [_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
  have he : ∑ i ∈ s, Measure.dirac (v i) U = ((s.filter fun i => v i ∈ U).card:ℝ≥0∞) := by
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : v i ∈ U <;> simp [Measure.dirac_apply' _ hU,hi]
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]

theorem card_up {U : Set X} (hU : MeasurableSet U) {ε : ℝ} (_hε : 0 ≤ ε)
    {E : Finset I} (he : (E.card:ℝ) ≤ ε*s.card)
    (hf : ∀ i ∈ s, i ∉ E → v i ∈ U) :
    (sample s hs v : Measure X).real Uᶜ ≤ ε := by
  rw [card _ _ _ hU.compl]
  apply (div_le_iff₀ (by exact_mod_cast hs.card_pos : 0 < (s.card:ℝ))).mpr
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  have h' := @Finset.mem_filter I (fun i => v i ∈ Uᶜ) (fun _ => Classical.propDecidable _) s i
  obtain ⟨hi,hi'⟩ := h'.mp hi
  exact by_contra fun h => hi' (hf i hi h)

variable [MetricSpace X] [BorelSpace X]
  {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X} {U : Set X} {ε : ℝ}

theorem below (h : Tendsto ν atTop (𝓝 μ)) (ho : IsOpen U) (hp : 0 < (μ:Measure X) U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ < (ν n:Measure X).real U := by
  obtain ⟨r,hr,hr'⟩ := exists_between hp
  have h₁ := hr'.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho)
  have hf : r ≠ ⊤ := ne_of_lt (hr'.trans (lt_top_iff_ne_top.mpr (measure_ne_top _ _)))
  refine ⟨r.toReal,ENNReal.toReal_pos hr.ne' hf,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf h₁] with n hn
  exact (ENNReal.toReal_lt_toReal hf (measure_ne_top _ _)).mpr hn

theorem above (h : Tendsto ν atTop (𝓝 μ)) (hc : IsClosed U) (hz : (μ:Measure X) U = 0)
    (hε : 0 < ε) : ∀ᶠ n in atTop, (ν n:Measure X).real U < ε := by
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hc
  rw [hz] at hh
  filter_upwards [eventually_lt_of_limsup_lt (hh.trans_lt (ENNReal.ofReal_pos.mpr hε))]
    with n hn
  simpa only [ENNReal.toReal_ofReal hε.le,Measure.real_def] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn

theorem positive (h : Tendsto ν atTop (𝓝 μ)) (hc : IsClosed U) (hε : 0 < ε)
    (hh : ∀ᶠ n in atTop, ε ≤ (ν n:Measure X).real U) :
    0 < (μ:Measure X) U := by
  apply pos_iff_ne_zero.mpr
  intro hz
  obtain ⟨_,hn,hn'⟩ := (hh.and (above h hc hz hε)).exists
  exact hn'.not_ge hn

theorem tiny (h : Tendsto ν atTop (𝓝 μ)) (ho : IsOpen U)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (ν n:Measure X).real U ≤ ε) :
    (μ:Measure X) U = 0 := by
  by_contra hn
  obtain ⟨δ,hδ,hh⟩ := below h ho (pos_iff_ne_zero.mpr hn)
  obtain ⟨_,ht,ht'⟩ := (hh.and (he δ hδ)).exists
  exact ht.not_ge ht'

end Empirical
end Directions.BandGap.Lift.Rank.Wild
