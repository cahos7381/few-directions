module

public import Directions.Rigidity.OasisLocal

/-!
# A logarithmic Green function carried by finite length pieces excludes the level
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Oasis

open Filter MeasureTheory Set Metric BandGap Mantle.Disc
open scoped Classical Topology
variable {μ ν ω ρ η : Measure ℂ} {K D S : Set ℂ} {c e b r C R B : ℝ}
    {a x z w : ℂ} {F : ℂ → ℂ}


theorem disc_regular (h : LogRegular μ z) : RegularAt μ z :=
  ⟨h.2,(log_regular_ae h).mono fun _ hx => hx.symm⟩

theorem slope_regular (h : RegularAt μ z) : LogRegular μ z := by
  refine ⟨?_,h.1⟩
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact h.2.mono (fun _ hx => hx.symm)

theorem no_piece [IsProbabilityMeasure ν]
    (h : SurfaceData μ) (hk : IsCompact K) (hr : 0<r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, planeLog μ z - (F z).re = c)
    (hν : Equilibrium K ν e) (hflat : ∀ᵐ z ∂μ.restrict K, planeLog ν z=e)
    (hL : LengthCarried ν) : μ K=0 := by
  have := h.finite
  obtain ⟨C,hC,hg⟩ := hν.local_contacts (μ:=μ) h.bounded
    (fun z => disc_regular (h.regular z)) h.continuous hk hr hs hf he hflat
  apply Measure.restrict_eq_zero.mp
  refine length_contact_zero (length_diffuse_restrict h.length K) hL Measure.restrict_le_self ?_
  filter_upwards [ae_restrict_mem hk.measurableSet,hg] with z hz hg'
  have hz' : z∈closedBall a (4*r) := closedBall_subset_closedBall (by linarith) (hs hz)
  exact ⟨h.regular z,slope_regular (hν.regular z),F,C,hf z hz',hC,hg'⟩

def LocalEquilibrium : Prop :=
  ∀ (μ : Measure ℂ), SurfaceData μ → ∀ K : Set ℂ, IsCompact K → 0<μ K →
    ∃ (ν : Measure ℂ) (e : ℝ), IsProbabilityMeasure ν ∧ Equilibrium K ν e ∧
      (∀ᵐ z ∂μ.restrict K, planeLog ν z=e) ∧ LengthCarried ν

theorem of_local_equilibrium (hp : LocalEquilibrium) : PlanePrinciple := by
  intro μ h F hf c
  by_contra hm
  obtain ⟨K,a,r,hk,hm',hr,hs,hf',he⟩ := local_piece h hf hm
  obtain ⟨ν,e,hpr,hν,hflat,hl⟩ := hp μ h K hk hm'
  exact hm'.ne' (no_piece h hk hr hs hf' he hν hflat hl)

theorem of_local_full (hp : LocalEquilibrium) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, RimSpectrum.Conclusions η N :=
  jamison_full_of_levels (level_of_plane (of_local_equilibrium hp))

end Oasis

end Directions
