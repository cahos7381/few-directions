module

public import Directions.Rigidity.OasisContact

/-!
# Rigidity from a length-carried equilibrium probability on a compact contact set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Metric BandGap Mantle.Disc
open scoped Classical Topology
variable {μ ν ω ρ η : Measure ℂ} {K D S : Set ℂ} {c e b r C R B : ℝ}
    {a x z w : ℂ} {F : ℂ → ℂ}

open Oasis

theorem jamison_compact_level (h : SurfaceData μ) (hf : ∀ z ∈ live μ, AnalyticAt ℂ F z)
    (hm : ¬ ∀ᵐ z ∂μ, planeLog μ z - (F z).re ≠ c) :
    ∃ (K : Set ℂ) (a : ℂ) (r : ℝ), IsCompact K ∧ 0<μ K ∧ 0<r ∧
      K ⊆ closedBall a r ∧ AnalyticOnNhd ℂ F (closedBall a (4*r)) ∧
      ∀ z ∈ K, planeLog μ z - (F z).re = c :=
  local_piece h hf hm

theorem jamison_green_level [IsProbabilityMeasure ν]
    (h : SurfaceData μ) (hk : IsCompact K) (hr : 0<r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, planeLog μ z - (F z).re = c)
    (hν : Equilibrium K ν e) (hflat : ∀ᵐ z ∂μ.restrict K, planeLog ν z=e)
    (hL : LengthCarried ν) : μ K=0 :=
  no_piece h hk hr hs hf he hν hflat hL

theorem jamison_plane_of_local (hp : LocalEquilibrium) : PlanePrinciple :=
  of_local_equilibrium hp

end Directions
