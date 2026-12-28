module

public import Directions.Rigidity.MastBridge
public import Directions.JamisonFirstFailure

/-!
# One analytic input for the sharp theorem, equality and the first failure spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mast

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}
open Sail Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
variable {p : Polynomial ℝ} {N s t q : ℝ} {χ : Set ℂ}


open Trace RimSpectrum
variable {V : ℕ → PlaneMap}

theorem affine_ordinary (h : AffineCloud Q φ V μ C α)
    (hd : AngularControl (moved Q φ V) μ Λ) (hc : SurfaceClear μ) :
    OrdinaryCuts μ (chartLaw Λ) Set.univ := by
  have := h.probability
  have := hd.law.finite
  have ht := from_cloud h.cloud (Eventually.of_forall h.regular) hd hc
  exact cloud_ordinary_global h.cloud (by norm_num)
    (seen_bound (affine_observation h hd.law 0)) ht

theorem affine_impossible (h : AffineCloud Q φ V μ C α)
    (hd : AngularControl (moved Q φ V) μ Λ) (hc : SurfaceClear μ) : False := by
  have := h.probability
  have := hd.law.finite
  obtain ⟨_,o,_,he,_,hm⟩ := Canopy.central h.cloud hd.law
    (Eventually.of_forall h.regular) (plain_clear hc)
  have ht := affine_ordinary h hd hc
  have hi := ordinary_input (SampleScreen.radius_nonneg o) (cloud_bound h o)
    (affine_screen h hd.law o) (affine_observation h hd.law o) MeasurableSet.univ ht
  exact affine_contradiction h hd.law o he.le hm hi
    (active_not_singular hd (affine_absolute h hd).slope)

/-- Only a potential-theoretic assertion, with no reference to directions,
finite samples, the conjecture, or a general-position condition. -/
def LevelPrinciple : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (C α B : ℝ), 0<C → 0<α → 0<B →
    (∀ᵐ z ∂μ, ‖z‖≤B) →
    (∀ z : ℂ, ∀ r : ℝ, 0<r → μ.real (Metric.ball z r) ≤ C*(2*r)^α) →
    (∀ᵐ z ∂μ, ZeroLineDensity μ z) → SurfaceClear μ

theorem apply_principle [IsProbabilityMeasure μ] (hp : LevelPrinciple)
    (h : Cloud atTop Q Q μ C α B) (hb : 0<B) (ha : AngularAbsolute μ Λ) :
    SurfaceClear μ := by
  refine hp μ C α B h.pos h.exponent hb h.compact ?_ ha.zero
  intro z r hr
  simpa only [Metric.ball,dist_eq_norm] using h.limit_disk hr z

theorem no_escape (hp : LevelPrinciple) : ¬ Escape := by
  rintro ⟨P,hg,hn,hm,hc⟩
  obtain ⟨φ,V,μ,Λ,C,α,κ,h,hd,_,ha⟩ :=
    affine_absolute_extract hg hn (Eventually.of_forall hc) hm
  have := h.probability
  exact affine_impossible h hd (apply_principle hp h.cloud (by norm_num) ha)

theorem classified (hp : LevelPrinciple) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, Conclusions η N :=
  jamison_uniform_reduction.mp (no_escape hp)

theorem sharp (hp : LevelPrinciple) : ∃ N, Jet.rigid_above N :=
  jamison_sharp_of_no_escape (no_escape hp)

end Mast

end Directions
