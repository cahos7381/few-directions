module

public import Directions.Margin.Turn28Limits

/-!
# Retained samples and the rotation of the limiting measure
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


theorem subsequence (h : Retained Q μ C α) (hφ : StrictMono φ) :
    Retained (Q ∘ φ) μ C α := by
  have ht := hφ.tendsto_atTop
  exact ⟨h.size.comp ht, fun i => h.positive (φ i), fun i => h.regular (φ i),
    fun i => h.bounded (φ i), fun i => h.ratio (φ i), fun i => h.nochief (φ i),
    h.probability,fun f hf => (h.limit f hf).comp ht,h.diffuse,h.graph,h.line,
    ⟨h.cloud.pos,h.cloud.exponent,h.cloud.size.comp ht,ht.eventually h.cloud.sub,
      h.cloud.count.along ht,ht.eventually h.cloud.bound,h.cloud.compact,
      fun f hf => (h.cloud.weak f hf).comp ht⟩⟩

theorem rotate (h : Retained Q μ C α) (hu : ‖u‖ = 1)
    (hn : ∀ i, ∀ d ∈ codes (Q i), u^2 * d ≠ -1) :
    Retained (push u ∘ Q) (spin u μ) C α := by
  have := h.probability
  have := h.diffuse
  refine ⟨size hu h.size,?_,fun i => regular hu (h.regular i).gen (hn i),
    fun i => bounded hu (h.bounded i),?_,fun i => nochief hu (h.nochief i),
    probability _, empirical_limit hu h.limit,diffuse hu,graph hu h.graph,
    line hu h.line,cloud hu h.cloud⟩
  · intro i
    rw [Function.comp_apply,card hu]
    exact h.positive i
  intro i
  rw [Function.comp_apply,lines_card hu,card hu]
  exact h.ratio i

theorem transfer (hu : ‖u‖ = 1) [IsFiniteMeasure Λ]
    (ha : ∀ᵐ d ∂Λ, ‖d‖ = 1) (hm : Λ.real Set.univ ≤ c)
    (hl : DirectionLimit Q Λ) (hn : ∀ᵐ d ∂Λ, u^2 * d ≠ -1) :
    IsFiniteMeasure (spin (u^2) Λ) ∧ (∀ᵐ d ∂spin (u^2) Λ, ‖d‖ = 1) ∧
    (spin (u^2) Λ).real Set.univ ≤ c ∧ DirectionLimit (push u ∘ Q) (spin (u^2) Λ) ∧
      (∀ᵐ d ∂spin (u^2) Λ, d ≠ -1) := by
  refine ⟨by unfold spin; infer_instance,?_,?_,directions hu hl,?_⟩
  · apply (ae_map_iff (measurable (u^2)).aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr
    exact ha.mono fun d hd => (norm (unit_sq hu) d).trans hd
  · rwa [Measure.real,spin,Measure.map_apply (measurable _) MeasurableSet.univ,Set.preimage_univ]
  exact (ae_map_iff (measurable (u^2)).aemeasurable
    ((measurableSet_singleton (-1 : ℂ)).compl)).mpr hn

end Directions.Turn28
