/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RigidityCriterion
public import Lift30.Flows.LiftStraight

/-!
# Passing the row hypotheses to every stationary marked extension
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

open MeasureTheory Topology
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {R : Readout K} {ν : ProbabilityMeasure (World K)} {M : ℝ}
    {π : ProbabilityMeasure (Layer K M)} {P : World K → Profile}


theorem Extension.routine (h : Extension R ν π)
    (hm : ∀ j, Measurable (fun w => (P w).T j))
    (ht : ∀ j, ∀ᵐ w ∂(ν : Measure (World K)), ∀ i,
      (P (shift (j,0) w)).T i = (P w).T (j+i) - (P w).T j)
    (hg : ∀ᵐ w ∂(ν : Measure (World K)), Directions.LatticeGap.UnitGrowth (P w).T) :
    ∀ᵐ x ∂(π : Measure (Layer K M)), Incidence.Regular (P (forget x)).T (clock x) := by
  refine Incidence.ClockLaw.routine (τ := fun x => (P (forget x)).T)
    ⟨fun j => (hm j).comp (measurable_project measurable_fst),measurable_clock,h.transfer hg,?_⟩
  intro k
  refine ⟨_,h.stationary.root k 0,?_⟩
  filter_upwards [h.temporal,h.transfer (ht k)] with x hx he j
  rw [root_eq]
  exact ⟨he j,hx k 0 j⟩

theorem Extension.returns (h : Extension R ν π)
    (hb : ∀ᵐ w ∂(ν : Measure (World K)), Base R w) :
    ∀ᵐ x ∂(π : Measure (Layer K M)), Incidence.Returns (Incidence.marks (R.vel x) (lifted x)) := by
  apply Incidence.returns (p := fun x => Incidence.marks (R.vel x) (lifted x))
  · exact fun i => (R.continuous_vel (M := M) i).measurable.prodMk (measurable_lifted (M := M) i)
  intro k
  refine ⟨_,h.stationary.root 0 k,?_⟩
  filter_upwards [h.transport,h.transfer hb] with x hx he j
  have hv := he.spatial 0 k (k+j)
  have hl := hx 0 k (k+j)
  rw [rank,Flow.initial,add_sub_cancel_left] at hv hl
  rw [root_eq]
  exact Prod.ext hv hl

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem Encoded.realizes {p : Profile} {w : World K} (he : Encoded R w p)
    {J : ℕ} (hf : (flow K).FinitePlots w J) (n : ℕ) : ∃ Q F, Incidence.Realizes p.grid J n Q F := by
  obtain ⟨Q,F,hp⟩ := hf n
  refine ⟨Q,F,hp.injective,hp.general,?_⟩
  intro i j hi hj hne ht
  exact hp.reads ht hi hj ((he.swap_iff _ _ _).mpr ⟨hne,rfl⟩)

end Lift30.Second
