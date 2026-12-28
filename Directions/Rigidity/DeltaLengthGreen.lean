module

public import Directions.Rigidity.JamisonLocalEquilibrium
public import Directions.Rigidity.JamisonEquilibrium
public import Directions.Rigidity.JamisonBandGapCauchy

/-!
# The sole remaining assertion is length carriage of logarithmic equilibrium
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace DeltaLength

open Filter MeasureTheory Set Metric BandGap Mantle.Disc
open scoped Classical Topology
variable {μ ν ω ρ η : Measure ℂ} {K D S : Set ℂ} {c e b r C R B : ℝ}
    {a x z w : ℂ} {F : ℂ → ℂ}


def Wolff : Prop :=
  ∀ (K : Set ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (e : ℝ),
    Optimum K ν e → Equilibrium K ν e → LengthCarried ν

theorem equilibrium_of_wolff (hw : Wolff) : Oasis.LocalEquilibrium := by
  intro μ h K hk hm
  have := h.finite
  have ha := fun z => Oasis.disc_regular (h.regular z)
  obtain ⟨ν,e,hp,hν⟩ := choose_optimum h.bounded ha h.continuous hk hm
  refine ⟨ν,e,hp,hν.equilibrium,?_,hw K ν e hν hν.equilibrium⟩
  exact hν.on_restriction h.bounded (lower_of_regular h.bounded ha h.continuous)

theorem plane_of_wolff (hw : Wolff) : PlanePrinciple :=
  Oasis.of_local_equilibrium (equilibrium_of_wolff hw)

theorem levels_of_wolff (hw : Wolff) : Mast.LevelPrinciple :=
  level_of_plane (plane_of_wolff hw)

end DeltaLength

end Directions
