module

public import Directions.Classification.Escape28Rotation

/-!
# Lossless passage from non-principal configurations to continuous rotations
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions

open Wiring Wiring.Sectors Trace Trace.SampleScreen Kinetic Slab
open BandGap BandGap.Escape28 OpenAngle28

variable {P : ℕ → Finset ℂ} {c : ℝ}

/-- A counterexample sequence with asymptotic ratio at most c < 2 would produce a
moving-cut law of the same or smaller mass. -/
theorem jamison_escape_input (hg : ∀ i, General (P i))
    (hs : Tendsto (fun i => (P i).card) atTop atTop) (hf : ∀ᶠ i in atTop, ¬ Chief (P i) 2)
    (hm : Upper P c) (hc : c < 2) :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ γ : Measure ℝ) (B : ℝ), IsProbabilityMeasure ρ ∧
      IsFiniteMeasure Λ ∧ IsFiniteMeasure γ ∧ Setting ρ Λ γ B ∧ Slab.mass Λ ≤ c := by
  obtain ⟨a,ha,he⟩ := choose_cap hc
  obtain ⟨_,_,_,_,_,h⟩ := Escape28.extract hg hs hf hm hc ha he
  have hp : 0 < a := by omega
  obtain ⟨ρ,Λ,γ,hh⟩ := h.input (by positivity) hc
  exact ⟨ρ,Λ,γ,_,hh⟩

/-- A general transfer principle. The final positive margin comes from using
an asymptotic upper bound at the contradiction step. -/
theorem jamison_escape_of_rotation (hc : c < 2)
    (h : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (Λ γ : Measure ℝ)
      [IsFiniteMeasure Λ] [IsFiniteMeasure γ] (B : ℝ),
        Setting ρ Λ γ B → Slab.mass Λ ≤ c → False) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ (c+η)*A.card → Chief A 2 := by
  by_contra! he
  choose P hg hs hm hf using fun n : ℕ => he (1/((n:ℝ)+1)) (by positivity) n
  have hn : Tendsto (fun i => (P i).card) atTop atTop :=
    tendsto_atTop_mono hs tendsto_id
  have hu : Upper P c := by
    intro ε hε
    have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hz.eventually_lt_const hε] with i hi
    exact (hm i).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨ρ,Λ,γ,B,hρ,hΛ,hγ,hl,hh⟩ :=
    jamison_escape_input hg hn (Eventually.of_forall hf) hu hc
  exact h _ _ _ _ hl hh

/-- Unconditional principal-conic range obtained from the previous continuous
rotation estimate. No extra numerical slack is spent on the discrete transition. -/
theorem jamison_escape_chief (hc : c < 69880/45961) :
    ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ c*A.card → Chief A 2 := by
  obtain ⟨η,hη,N,hn⟩ := jamison_escape_of_rotation (c := c) (by linarith)
    fun _ _ _ _ _ _ _ hs hm => hc.not_ge (hs.lower_bound.trans hm)
  exact ⟨N,fun A hg ha hm => hn A hg ha
    (hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (by positivity)))⟩

end Directions
