module

public import Directions.Classification.Escape28Setting
public import Directions.JamisonRotationBudget

/-!
# A single pair of measures supplies every admissible orientation of the rotation test
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors Trace Trace.SampleScreen Kinetic Slab

variable {Q S : ℕ → Finset ℂ} {μ Λ Δ : Measure ℂ} {M B c : ℝ}

/-- The exceptional set uses the double-angle coordinate and can be chosen once
for the entire sequence. No further extraction depends on the orientation. -/
theorem Adapted.simultaneous (h : Adapted Q μ Λ M B c) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ u : ℂ, ‖u‖ = 1 → u^2 ∉ E →
      Adapted (Turn28.push u ∘ Q) (Turn28.spin u μ) (Turn28.spin (u^2) Λ) M B c ∧
      (∀ᵐ d ∂Turn28.spin (u^2) Λ, d ≠ -1) ∧
      ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧
        Setting (centered (Turn28.spin u μ) 0) (chartLaw (Turn28.spin (u^2) Λ)) γ B := by
  have := h.arc.finite
  let f : ℂ → ℂ := fun d => -1 / d
  have ha : {a | 0 < Λ {d | f d = a}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := Λ) (g := f) (by unfold f; fun_prop)
  have hc := (Set.countable_iUnion (fun i => (codes (Q i)).countable_toSet)).image f
  refine ⟨_,hc.union ha,?_⟩
  intro u hu he
  have hs (i : ℕ) (d : ℂ) (hd : d ∈ codes (Q i)) (hf : u^2*d = -1) : False :=
    he (.inl ⟨d,Set.mem_iUnion.mpr ⟨i,hd⟩,Turn28.exceptional _ _ hf⟩)
  have hn : ∀ᵐ d ∂Λ, u^2*d ≠ -1 := by
    rw [ae_iff]
    apply measure_mono_null (t := {d | f d = u^2})
    · intro d hd
      exact Turn28.exceptional _ _ (not_not.mp hd)
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun h => he (.inr h)))
  obtain ⟨hr,ht⟩ := h.rotate hu hs hn
  exact ⟨hr,ht,hr.setting ht⟩

/-- The two original weak limits are retained in the hypothesis. The direction
limit after deletion may be smaller, and has the same upper bound. -/
theorem Limit.input (h : Limit S μ Δ B c) (hb : 0 < B) (hc : c < 2) :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ γ : Measure ℝ), IsProbabilityMeasure ρ ∧
      IsFiniteMeasure Λ ∧ IsFiniteMeasure γ ∧ Setting ρ Λ γ B ∧ Slab.mass Λ ≤ c := by
  obtain ⟨_,_,_,_,_,_,ha⟩ := h.adapted hb hc
  obtain ⟨u,_,hr,hn⟩ := ha.orient
  obtain ⟨γ,hγ,hs⟩ := hr.setting hn
  have := hr.probability
  have := hr.arc.finite
  refine ⟨_,_,γ,?_,?_,hγ,hs,?_⟩
  · infer_instance
  · infer_instance
  rw [Breeze.chart_mass]
  exact hr.mass

/-- In particular a limiting obstruction below two already needs this much
absolutely continuous angular mass, with no numerical loss for trimming. -/
theorem Limit.lower (h : Limit S μ Δ B c) (hb : 0 < B) (hc : c < 2) :
    69880/45961 ≤ c := by
  obtain ⟨ρ,Λ,γ,hρ,hΛ,_,hs,hm⟩ := h.input hb hc
  exact hs.lower_bound.trans hm

end Directions.BandGap.Escape28
