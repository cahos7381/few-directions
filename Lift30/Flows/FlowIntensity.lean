/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowSwap

/-!
# A finite counting bound on the intensity of a stationary event
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

variable {I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {L : I → Ω → Ω} {E : Set Ω}

/-- Events observed at re-rooted locations may overlap. Only the number of
locations at which the event holds enters the estimate. -/
theorem intensity_bound (hL : ∀ i, MeasurePreserving (L i) μ μ)
    (hE : MeasurableSet E) (s : Finset I) {C : ℕ}
    (hc : ∀ᵐ ω ∂μ, #{i ∈ s | L i ω ∈ E} ≤ C) :
    (s.card:ℝ) * μ.real E ≤ C * μ.real Set.univ := by
  let F (i : I) := (L i ⁻¹' E).indicator (1 : Ω → ℝ)
  have hi (i : I) : Integrable (F i) μ :=
    (integrable_const _).indicator ((hL i).measurable hE)
  have hm (i : I) : (∫ x, F i x ∂μ) = μ.real E := by
    unfold F
    rw [integral_indicator_one ((hL i).measurable hE),
      (hL i).measureReal_preimage hE.nullMeasurableSet]
  have he (ω : Ω) : (∑ i ∈ s, F i ω) = (#{i ∈ s | L i ω ∈ E} : ℝ) := by
    simp [F, Set.indicator, sum_boole]
  have hh : (fun ω => ∑ i ∈ s, F i ω) ≤ᵐ[μ] (fun _ => (C:ℝ)) := by
    filter_upwards [hc] with x hx
    rw [he]
    exact_mod_cast hx
  have ht := integral_mono_ae (integrable_finsetSum s (fun i _ => hi i))
    (integrable_const _) hh
  rw [integral_finsetSum s (fun i _ => hi i), integral_const, smul_eq_mul, mul_comm _ (C:ℝ)] at ht
  simpa only [hm, sum_const, nsmul_eq_mul] using ht

theorem intensity_scaled (hL : ∀ i, MeasurePreserving (L i) μ μ)
    (hE : MeasurableSet E) (s : Finset I) (hp : s.Nonempty) {q D : ℕ}
    (hc : ∀ᵐ ω ∂μ, q * #{i ∈ s | L i ω ∈ E} ≤ D * s.card) :
    (q:ℝ) * μ.real E ≤ D * μ.real Set.univ := by
  let C := (D * s.card) / q
  by_cases hq : q = 0
  · rw [hq, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have hc' : ∀ᵐ ω ∂μ, #{i ∈ s | L i ω ∈ E} ≤ C := by
    filter_upwards [hc] with ω hω
    rw [mul_comm] at hω
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq)).mpr hω
  have h := intensity_bound hL hE s hc'
  have hC : (q:ℝ) * C ≤ (D:ℝ) * s.card := by exact_mod_cast Nat.mul_div_le (D * s.card) q
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.card by exact_mod_cast hp.card_pos)
  calc
    _ = q * ((s.card:ℝ) * μ.real E) := by ring
    _ ≤ q * (C * μ.real Set.univ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = q * (C:ℝ) * μ.real Set.univ := by ring
    _ ≤ D * (s.card:ℝ) * μ.real Set.univ := mul_le_mul_of_nonneg_right hC measureReal_nonneg
    _ = _ := by ring

theorem null_of_intensity {D : ℝ} (h : ∀ q : ℕ, 0 < q → (q:ℝ) * μ.real E ≤ D) :
    μ E = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hh
  have hp := lt_of_le_of_ne (measureReal_nonneg : 0 ≤ μ.real E) (Ne.symm hh)
  obtain ⟨q,hq⟩ := exists_nat_gt (max (D / μ.real E) 0)
  exact ((div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hq)).not_ge
    (h q (by exact_mod_cast (le_max_right _ _).trans_lt hq))

end Directions.BandGap.Lift.Rank
