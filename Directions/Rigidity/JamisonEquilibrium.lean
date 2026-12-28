module

public import Directions.Rigidity.Mantle27DiscContact
public import Directions.Rigidity.JamisonCapacity

/-!
# Lower bound, equilibrium and comparison at compact contacts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle.Disc Real Metric
open scoped Classical Topology
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] 
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

theorem jamison_optimum_floor [IsProbabilityMeasure ν] (h : Optimum K ν e) (z : ℂ) :
    e ≤ potential ν z := h.floor z

theorem jamison_optimum_trace [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hb : BoundedMass μ) (hμ : LowerEnergy μ c) :
    ∀ᵐ z ∂μ.restrict K, potential ν z = e :=
  h.on_restriction hb hμ

theorem jamison_equilibrium_contact (hb : BoundedMass μ) (ha : ∀ z, RegularAt μ z)
    (hc : Continuous (potential μ)) (hk : IsCompact K) (hm : 0 < μ K)
    (hr : 0 < r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, potential μ z - (F z).re = c) :
    ∃ (ν : Measure ℂ) (e C : ℝ), IsProbabilityMeasure ν ∧ Equilibrium K ν e ∧
      Optimum K ν e ∧ 0 ≤ C ∧ ∀ᵐ z ∂μ.restrict K,
        IsLocalMax (fun x => potential μ x - (F x).re - C * potential ν x) z :=
  equilibrium_contact hb ha hc hk hm hr hs hf he

end Directions
