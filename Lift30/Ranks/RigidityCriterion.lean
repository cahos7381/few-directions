module

public import Lift30.Ranks.RigidityConcrete
public import Lift30.Flows.FlowPlot
public import Lift30.Flows.PathsProject

/-! # Conditional affine rigidity and the original sampling law -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
open Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A stationary marked law admits the affine conclusion for each extension
once its profiles, time cocycle, and finite plots have been recovered. -/
def AffineCriterion (R : Readout K) : Prop :=
  ∀ (ν : ProbabilityMeasure (World K)) (P : World K → Profile),
    (flow K).Stationary (ν : Measure (World K)) →
    (∀ j, Measurable (fun w => (P w).T j)) →
    (∀ j, ∀ᵐ w ∂(ν : Measure (World K)), ∀ i,
      (P (shift (j,0) w)).T i = (P w).T (j+i) - (P w).T j) →
    (∀ᵐ w ∂(ν : Measure (World K)), Encoded R w (P w) ∧ (∃ J, (flow K).FinitePlots w J) ∧
      Tail.Preliminary (P w).grid (P w).V (P w).U (P w).T) →
    AffineInput R ν

end Lift30.Second
