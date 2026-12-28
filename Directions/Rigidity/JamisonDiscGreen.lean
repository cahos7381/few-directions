module

public import Directions.Rigidity.Mantle27DiscGreen

/-!
# Comparison with a Green function on a punctured disk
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

theorem jamison_perforated (hk : IsClosed K)
    (hc : ∀ x ∈ closedBall a R \ K, ContinuousWithinAt u (closedBall a R) x)
    (hs : SubmeanOn u (ball a R \ K))
    (hh : ∀ x ∈ closedBall a R ∩ K, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝[closedBall a R] x, u y < ε)
    (hb : ∀ x ∈ sphere a R, u x ≤ 0) : ∀ x ∈ closedBall a R \ K, u x ≤ 0 :=
  perforated hk hc hs hh hb

theorem jamison_local_contacts [IsProbabilityMeasure ν]
    (h : Equilibrium K ν e) (hb : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hk : IsCompact K) (hr : 0 < r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, potential μ z - (F z).re = c)
    (he' : ∀ᵐ z ∂μ.restrict K, potential ν z = e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.restrict K,
      IsLocalMax (fun x => potential μ x - (F x).re - C * potential ν x) z :=
  h.local_contacts hb ha hc hk hr hs hf he he'

end Directions
