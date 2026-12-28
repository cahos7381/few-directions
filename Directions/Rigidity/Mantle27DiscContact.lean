module

public import Directions.Rigidity.Mantle27DiscMin

/-!
# Equilibrium probability and upper contact for a local analytic level set
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

omit [IsFiniteMeasure ν] in
theorem Optimum.on_restriction [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hb : BoundedMass μ) (hμ : LowerEnergy μ c) :
    ∀ᵐ z ∂μ.restrict K, potential ν z = e :=
  (h.upper hb hμ).mono fun z hz => le_antisymm hz (h.floor z)

theorem equilibrium_contact (hb : BoundedMass μ) (ha : ∀ z, RegularAt μ z)
    (hc : Continuous (potential μ)) (hk : IsCompact K) (hm : 0 < μ K)
    (hr : 0 < r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, potential μ z - (F z).re = c) :
    ∃ (ν : Measure ℂ) (e C : ℝ), IsProbabilityMeasure ν ∧ Equilibrium K ν e ∧
      Optimum K ν e ∧ 0 ≤ C ∧ ∀ᵐ z ∂μ.restrict K,
        IsLocalMax (fun x => potential μ x - (F x).re - C * potential ν x) z := by
  obtain ⟨ν,e,hp,h⟩ := choose_optimum hb ha hc hk hm
  have h₀ := h.on_restriction hb (lower_of_regular hb ha hc)
  obtain ⟨C,hC,ht⟩ := h.equilibrium.local_contacts hb ha hc hk hr hs hf he h₀
  exact ⟨ν,e,C,hp,h.equilibrium,h,hC,ht⟩

end Disc

end Directions.Mantle
