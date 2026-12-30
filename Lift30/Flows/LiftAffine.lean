/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftTransfer

/-!
# The affine-lift theorem for the stationary second marginal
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


theorem affine_input (R : Readout K) : AffineCriterion R := by
  intro ν P _ hm ht hp M π h
  have hb := hp.mono fun _ hw => hw.1.base
  have hr := h.routine hm ht (hp.mono fun _ hw => hw.2.2.second)
  filter_upwards [h.transfer hp,h.crossings hb,h.returns hb,hr] with x hx hs hf hg
  obtain ⟨he,⟨J,hp'⟩,ha⟩ := hx
  let p := P (forget x)
  have hv : p.V = R.vel x := he.velocities
  have he' : ∀ i j, i ≠ j → lifted x j-lifted x i =
      clock x (p.grid.hit i j)*(p.V j-p.V i) := by
    intro i j hij
    have hl := (he.swap_iff (p.grid.hit i j) i j).mpr ⟨hij,rfl⟩
    rw [hv]
    exact hs _ _ _ hl.symm
  have hr' : Incidence.Row p.grid p.V p.U p.T (lifted x) (clock x) :=
    ⟨ha,⟨|M|,fun i => z_bound x 0 i⟩,he',hg,J,he.realizes hp'⟩
  change Incidence.Straight (R.vel x) (lifted x)
  rw [← hv] at hf ⊢
  exact hr'.straight hf

end Lift30.Second
