/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepRows
public import Lift30.BelowTwo

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω}

def simplePart (P : Flow Ω) := P.lone ∩ {x | P.UniquePartners x}

theorem unique_root (P : Flow Ω) (x : Ω) (t k : ℤ) :
    P.UniquePartners (P.root x t k) ↔ P.UniquePartners x := by
  constructor
  · intro h u a b c h₁ h₂
    have hf := h ((P.swap_root x t k (u-t) a b).mpr (by rwa [add_sub_cancel]))
      ((P.swap_root x t k (u-t) a c).mpr (by rwa [add_sub_cancel]))
    exact (P.bij x t).1 (sub_left_inj.mp hf)
  intro h u a b c h₁ h₂
  obtain ⟨i,hi⟩ := (P.bij x t).2 (a+k)
  obtain ⟨j,hj⟩ := (P.bij x t).2 (b+k)
  obtain ⟨l,hl⟩ := (P.bij x t).2 (c+k)
  have he : P.rank x t i - k = a := by omega
  have he' : P.rank x t j - k = b := by omega
  have he'' : P.rank x t l - k = c := by omega
  rw [←he,←he',P.swap_root] at h₁
  rw [←he,←he'',P.swap_root] at h₂
  rw [←he',←he'',h h₁ h₂]

theorem simple_root (P : Flow Ω) (t k : ℤ) :
    (fun x => P.root x t k) ⁻¹' P.simplePart = P.simplePart := by
  unfold simplePart
  rw [Set.preimage_inter,P.lone_root]
  ext x
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,P.unique_root]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_simple (h : P.Stationary μ) :
    MeasurableSet P.simplePart := by
  apply h.measurable_lone.inter
  simp only [UniquePartners,Set.ofPred_forall]
  refine .iInter fun t => .iInter fun i => .iInter fun k => .iInter fun a => ?_
  exact (h.measurable_swap t i k).imp
    ((h.measurable_swap t i a).imp (MeasurableSet.const _))

theorem Stationary.simple (h : P.Stationary μ) :
    P.Stationary (μ.restrict P.simplePart) := by
  have hr (t a : ℤ) : MeasurePreserving (fun x => P.root x t a)
      (μ.restrict P.simplePart) (μ.restrict P.simplePart) := by
    have he := (h.root t a).restrict_preimage h.measurable_simple
    rwa [simple_root] at he
  refine ⟨fun j => ?_,fun j => ?_,h.ranks⟩
  · simpa only [Flow.root,P.space.zero] using hr j 0
  simpa only [Flow.root,P.time.zero] using hr 0 j

end Flow

namespace Drawing
variable {B : ℝ} {μ : Measure (State B)}

/-- A positive-mass stationary physical sample with injective speed and at most
one partner per particle and column is forbidden by the bounded obstruction. -/
theorem no_simple [IsFiniteMeasure μ] [NeZero μ] (h : (system B).Stationary μ)
    (ht : Integrable (system B).stepSize μ) (hr : ∀ᵐ x ∂μ, Readable x)
    (hu : ∀ᵐ x ∂μ, (system B).UniquePartners x)
    (hi : ∀ᵐ x ∂μ, Injective ((system B).speed x)) : False := by
  have : NeZero (μ.map encode) :=
    ⟨(Measure.map_ne_zero_iff (encode_measurable h).aemeasurable).mpr (NeZero.ne μ)⟩
  obtain ⟨F,hF⟩ := encode_rows h ht hr hu hi
  exact no_rows _ _ F hF

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}

theorem Weak.no_simple (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Injective ((system B).speed x) →
      ¬(system B).UniquePartners x := by
  let μ := (ν : Measure (State B)).restrict (system B).simplePart
  have hm : μ = 0 := by
    by_contra hn
    let : NeZero μ := ⟨hn⟩
    have hs : ∀ᵐ x ∂μ, x ∈ (system B).simplePart :=
      ae_restrict_mem e.stationary.measurable_simple
    exact Drawing.no_simple e.stationary.simple e.integrable_step.integrableOn
      (ae_restrict_of_ae e.readable) (hs.mono fun _ hh => hh.2) (hs.mono fun _ hh => hh.1)
  rw [ae_iff]
  apply measure_mono_null _ (Measure.restrict_eq_zero.mp hm)
  intro x hx
  by_contra hh
  exact hx (fun hi hu => hh ⟨hi,hu⟩)

theorem Weak.exclude_injective (e : Weak h φ ν)
    (hu : ∀ᵐ x ∂(ν : Measure (State B)), Injective ((system B).speed x) →
      (system B).UniquePartners x) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) := by
  filter_upwards [e.no_simple,hu] with x hn hh hi
  exact hn hi (hh hi)

end Drawing
end Directions.BandGap.Lift.Rank.Wild
