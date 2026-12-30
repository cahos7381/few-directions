/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseWeak
public import Frontier.Flows.RichLaw

/-!
# Physical clocks on the part with distinct velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω} {i j k t : ℤ}

/-- Undefined or ambiguous times are set to zero on exceptional states. -/
def timeOf (P : Flow Ω) (ω : Ω) (i j : ℤ) : ℤ :=
  if h : ∃! t, P.Swap ω t i j then h.choose else 0

theorem Single.timeOf_eq (hs : P.Single ω) (ht : P.Swap ω t i j) : P.timeOf ω i j=t := by
  have h : ∃! t, P.Swap ω t i j := ⟨t,ht,fun _ hu => hs hu ht⟩
  rw [Flow.timeOf,dite_eq_left h]
  exact hs h.choose_spec.1 ht

theorem Single.common_time (hs : P.Single ω) (hc : P.Complete ω) :
    Rich.common (P.timeOf ω) = P.together ω := by
  ext i j k
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨a,ha⟩ := hc i j h₁
    obtain ⟨b,hb⟩ := hc i k h₂
    rw [hs.timeOf_eq ha,hs.timeOf_eq hb] at h₃
    exact ⟨a,ha,h₃.symm ▸ hb⟩
  rintro ⟨a,ha,hb⟩
  exact ⟨ha.ne,hb.ne,(hs.timeOf_eq ha).trans (hs.timeOf_eq hb).symm⟩

theorem HasRayPlots.physical (h : P.HasRayPlots ω) (hs : P.Single ω)
    (hd : P.Travelling ω) (hi : Injective (P.speed ω)) :
    Rich.Physical (P.timeOf ω) := by
  intro n L
  obtain ⟨Q,D,G,hp⟩ := h L n
  refine ⟨Q,D,hp.injective,?_,?_,?_⟩
  · intro i j h₁ h₂ h₃
    have he := hd.contacts (hi.ne h₃)
    rw [hs.timeOf_eq he]
    exact hp.reads h₁ h₂ he
  · rw [hs.common_time (hd.complete hi)]
    exact fun _ _ _ h₁ h₂ h₃ h₄ h₅ =>
      hp.trace h₁ h₂ h₃ h₄ h₅ (hp.visible h₁ h₂ (hi.ne h₄))
  intro a ha x hx y hy hxy
  apply hp.free a ha x hx y hy hxy
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  exact hp.visible hi' hj' (hi.ne (ne_of_apply_ne _ hxy))

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_timeOf (h : P.Stationary μ) (i j : ℤ) :
    Measurable (fun ω => P.timeOf ω i j) := by
  let E (t : ℤ) := {ω | P.Swap ω t i j ∧ ∀ s, P.Swap ω s i j → s=t}
  have hm (t : ℤ) : MeasurableSet (E t) := by
    simp only [E,Set.ofPred_and,Set.ofPred_forall]
    refine (h.measurable_swap _ _ _).inter (.iInter fun s => ?_)
    by_cases he : s=t
    · simp [he]
    simp only [he,imp_false]
    exact (h.measurable_swap s i j).compl
  apply measurable_to_countable'
  intro t
  have he : (fun ω => P.timeOf ω i j) ⁻¹' {t} = E t ∪
      ((⋃ s, E s)ᶜ ∩ {ω | (0:ℤ)=t}) := by
    ext ω
    change P.timeOf ω i j = t ↔ ω ∈ E t ∨ (¬ ω ∈ ⋃ s, E s) ∧ (0:ℤ)=t
    rw [Flow.timeOf,Set.mem_iUnion]
    split
    · rename_i h₀
      have hx := h₀.choose_spec
      exact ⟨fun hh => Or.inl (hh ▸ hx),fun hh =>
        hh.elim (fun ht => ht.2 _ hx.1) (fun hh => False.elim (hh.1 ⟨_,hx⟩))⟩
    rename_i h₀
    exact ⟨fun hh => Or.inr ⟨h₀,hh⟩,fun hh =>
      hh.elim (fun ht => False.elim (h₀ ⟨_,ht⟩)) And.right⟩
  rw [he]
  exact (hm t).union ((MeasurableSet.iUnion hm).compl.inter (MeasurableSet.const _))

variable [IsFiniteMeasure μ]

theorem Stationary.physical (h : P.Stationary μ) (hi : Integrable P.stepSize μ)
    (hs : ∀ᵐ ω ∂μ, P.Single ω) (hv : ∀ᵐ ω ∂μ, Injective (P.speed ω))
    (hp : ∀ᵐ ω ∂μ, P.HasRayPlots ω) : Rich.PhysicalLaw μ P.timeOf := by
  have hc : ∀ᵐ ω ∂μ, Rich.common (P.timeOf ω) = P.together ω := by
    filter_upwards [hs,h.drifts hi,hv] with ω hs' hd hv'
    exact hs'.common_time (Travelling.complete hd hv')
  constructor
  · intro i j k
    simp only [Rich.common,Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (h.measurable_timeOf i j) (h.measurable_timeOf i k)))
  · intro a
    refine ⟨_,h.root 0 a,?_⟩
    filter_upwards [hc,(h.root 0 a).quasiMeasurePreserving.ae hc] with ω h₁ h₂
    intro i j k
    rw [h₁,h₂]
    have he := P.together_root ω 0 a (a+i) (a+j) (a+k)
    simpa only [renumber,P.initial,add_sub_cancel_left] using he
  · filter_upwards [hc,hs,h.finite_swaps hi] with ω hc' hs' hf
    rw [hc']
    exact hs'.finite_together hf
  filter_upwards [hs,h.drifts hi,hv,hp] with ω hs' hd hv' hp'
  exact hp'.physical hs' hd hv'

end Flow

end Directions.BandGap.Lift.Rank.Wild
