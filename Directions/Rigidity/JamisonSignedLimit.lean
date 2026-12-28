module

public import Directions.Rigidity.OrchardWitness

/-!
# Asymptotic formula for the signed Hankel determinant under rank perturbations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Orchard
open Canopy Fekete Bearing Frost Plex BandGap
variable {H : ℕ → Finset ℂ} {t : ℕ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ} {E M T : ℝ}
variable [IsFiniteMeasure μ]


theorem jamison_signed_exponent (hp : PointLaw μ B) (hv : v.im≠0)
    (ha : Fraction μ A) (hd : Fraction μ D) (hF : Continuous F)
    (h : Split Q R S (partMeasure μ A) ν b C α B)
    (hs : Continuous (sheet μ Λ A D F v))
    (ho : Ordered (partMeasure μ A) ν v (sheet μ Λ A D F v) c) :
    value ν v (sheet μ Λ A D F v) = exponent μ Λ A D b F v :=
  ordered_exponent hp hv ha hd hF h hs ho

theorem jamison_signed_upper (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F)
    (hb : Portion Q l b) (hβ : 0<b) (hl : b<(partMeasure μ A).real Set.univ) :
    Dominates Q R l t (weights Q H R ω F t) (exponent μ Λ A D b F v) :=
  h.dominates ht hv hf hb hβ hl

theorem jamison_signed_realized (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F)
    (hb : Portion Q l b) (hβ : 0<b) (hl : b<(partMeasure μ A).real Set.univ)
    (hc : SurfaceClear μ) (hF : ∀ x∈live μ, AnalyticAt ℂ F (project v x)) :
    ∃ (φ r : ℕ → ℕ) (E : ℝ) (Z : (i : ℕ) → Matrix (Fin (l (φ i))) (Fin (l (φ i))) ℂ),
      StrictMono φ ∧ Hit (Q ∘ φ) (R ∘ φ) (l ∘ φ) r E (t ∘ φ) (weights Q H R ω F t ∘ φ)
        (exponent μ Λ A D b F v) Z :=
  h.hit ht hv hf hb hβ hl hc hF

end Directions
