module

public import Directions.Rigidity.SailUniform

/-!
# Uniform growth and the exact charged exponent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}

open Fekete Bearing Canopy Wiring
variable {n m k : ℕ} {u : ℂ → ℂ}
open Sail Trace.SampleScreen
variable [IsFiniteMeasure μ] {N : ℝ} {p : Polynomial ℝ}

theorem jamison_signed_side_charge (hp : PointLaw μ B) (hv : v.im≠0)
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    rayPotential (sameCharge μ S T) v.re |v.im| =
      Bearing.compensation (μ.restrict S) (μ.restrict T) v :=
  charge_ray hp hv hs ht

theorem jamison_signed_charged (hp : PointLaw μ B) (h : DirectionLaw Q Λ) (hn : ∀ᵐ d ∂Λ,d≠-1)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hb : 0≤b)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (a g : ℂ → ℝ) :
    (Orchard.exponent μ Λ a g b F v + Bearing.compensation (μ.restrict S) (μ.restrict T) v) / Real.pi =
      chargedValue μ a g b F (pencilCharge μ (chartLaw Λ) b S T) v :=
  charged hp h.arc hn hs ht hb hf hw hk hv a g

theorem jamison_signed_growth (h : Patch Q H (fun i => L i ∪ J i) μ Λ a g
      (fun i => Spire.signs (L i)) C α B)
    (hp : ∀ᶠ i in atTop, Regular (Q i)) (hd : ∀ᶠ i in atTop, Disjoint (L i) (J i))
    (hf : Continuous F) (hk : 0≤K) (he : 0≤E) (hb : Portion Q l b) (hl : b<1) :
    ∃ M : ℝ, ∀ᶠ i in atTop,
      ∀ {k : ℕ} {Z : Matrix (Fin (l i)) (Fin (l i)) ℂ}, Allowed (Q i).card k E Z →
      ∀ v : ℂ, v.im≠0 → ‖v‖≤K → target (L i) (J i) (Q i) (H i) F Z v ≠ 0 →
        scale (Q i) * Real.log ‖target (L i) (J i) (Q i) (H i) F Z v‖ ≤ M*light v :=
  uniform_growth h hp hd hf hk he hb hl

end Directions
