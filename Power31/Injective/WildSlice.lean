/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.InjectPhysical
public import Frontier.Flows.WildReduction

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow

variable {Ω : Type*} {P : Flow Ω}

/-- The event that distinct particles have distinct asymptotic velocities. -/
def lone (P : Flow Ω) := {x | Injective (P.speed x)}

theorem lone_root (P : Flow Ω) (t a : ℤ) :
    (fun x => P.root x t a) ⁻¹' P.lone = P.lone := by
  ext x
  change Injective (P.speed (P.root x t a)) ↔ Injective (P.speed x)
  constructor
  · intro h i j he
    have e := h (show P.speed (P.root x t a) (P.rank x t i - a) =
                  P.speed (P.root x t a) (P.rank x t j - a) by rw [speed_root,speed_root,he])
    exact (P.bij x t).1 (sub_left_inj.mp e)
  intro h i j
  obtain ⟨r,hr⟩ := (P.bij x t).2 (i+a)
  obtain ⟨s,hs⟩ := (P.bij x t).2 (j+a)
  have er : P.rank x t r - a = i := by omega
  have es : P.rank x t s - a = j := by omega
  rw [←er,←es,speed_root,speed_root]
  exact fun e => by rw [h e]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_lone (h : P.Stationary μ) :
    MeasurableSet P.lone := by
  have ho : P.lone = ⋂ i : ℤ, ⋂ j : ℤ,
      {x | P.speed x i = P.speed x j → i = j} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,lone]
    exact ⟨fun h i j => @h i j,fun h i j => h i j⟩
  rw [ho]
  refine .iInter fun i => .iInter fun j => ?_
  by_cases he : i=j
  · simp [he]
  simp only [he,imp_false]
  exact (measurableSet_eq_fun (h.measurable_speed i) (h.measurable_speed j)).compl

theorem Stationary.lone (h : P.Stationary μ) :
    P.Stationary (μ.restrict P.lone) := by
  have hr (t a : ℤ) : MeasurePreserving (fun x => P.root x t a)
      (μ.restrict P.lone) (μ.restrict P.lone) := by
    have he := (h.root t a).restrict_preimage h.measurable_lone
    rwa [lone_root] at he
  refine ⟨fun j => ?_,fun j => ?_,h.ranks⟩
  · simpa only [Flow.root,P.space.zero] using hr j 0
  simpa only [Flow.root,P.time.zero] using hr 0 j

end Flow

namespace Drawing
open Wiring
variable {B : ℝ} {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.injective_physical (e : Weak h φ ν) (hl : SlowLines P D) :
    Rich.PhysicalLaw ((ν : Measure (State B)).restrict (system B).lone)
      (system B).timeOf :=
  e.stationary.lone.physical e.integrable_step.integrableOn (ae_restrict_of_ae e.single)
    (ae_restrict_mem e.stationary.measurable_lone) (ae_restrict_of_ae (e.ray_plots hl))

end Drawing

end Directions.BandGap.Lift.Rank.Wild
