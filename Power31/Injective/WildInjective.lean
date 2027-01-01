/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintCross

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open Bands
open Walking

theorem Kit_rigidity [IsFiniteMeasure μ] (hs : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (hp : Rich.PhysicalLaw μ (system B).timeOf) (L : ℝ) :
    ∀ᵐ x ∂μ, Nonempty (Kit x L) → Rigidity x L := by
  obtain ⟨η,_,hη⟩ := band_law hs hi L
  filter_upwards [hη,starts hs hi hp L] with x hband hx hk
  obtain ⟨D⟩ := hk
  apply Kit.Packet.finish D hband
  intro F
  obtain ⟨ν,φ,hφ,ht⟩ := F.trial
  refine ⟨φ,hφ,Walking.center L x,ht.small hx hs ?_⟩
  filter_upwards [ht.run hx] with y hy
  obtain ⟨R⟩ := hy
  exact R.ready

variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

/-- In the slowly growing collinear regime, the limiting speed cannot be injective.
No displacement bound and no bound on simultaneous partners are required. -/
theorem Weak.no_injective (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) := by
  apply e.exclude_kits hl
  intro L
  exact Kit_rigidity e.stationary.lone e.intact (e.injective_physical hl) L

theorem Weak.no_injective_multiple (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)),
      ¬(Injective ((system B).speed x) ∧ ¬(system B).UniquePartners x) := by
  filter_upwards [e.no_injective hl] with x hx hh
  exact hx hh.1

end Drawing
end Directions.BandGap.Lift.Rank.Wild
