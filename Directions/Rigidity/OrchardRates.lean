module

public import Directions.Rigidity.OrchardPatches

/-!
# Limit of the optimal signed Hankel rate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Canopy Fekete Bearing Frost Plex BandGap
variable {H : ℕ → Finset ℂ} {t : ℕ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ} {E M T : ℝ}
variable [IsFiniteMeasure μ]

theorem Patch.trial (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F)
    (hb : Portion Q l b) (hβ : 0<b) (hl : b<(partMeasure μ A).real Set.univ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Dominates (Q ∘ φ) (R ∘ φ) (l ∘ φ) (t ∘ φ) (weights Q H R ω F t ∘ φ)
        (exponent μ Λ A D b F v) ∧
      (SurfaceClear μ → (∀ x∈live μ, AnalyticAt ℂ F (project v x)) →
        Attained (Q ∘ φ) (R ∘ φ) (l ∘ φ) (t ∘ φ) (weights Q H R ω F t ∘ φ)
          (exponent μ Λ A D b F v)) := by
  obtain ⟨hs,ha⟩ := h.approx ht hv hf
  have := isFiniteMeasure_of_le _ h.active.part_le
  obtain ⟨φ,S,ν,c,hφ,hk,ho,hD,hL⟩ := Canopy.trial h.domain ht hv (h.nonzero ht hv F)
    ha hs hb hβ hl
  have he := ordered_exponent (point_law h.points h.positive) hv h.active h.retained
    hf hk hs ho
  rw [he] at hD hL
  exact ⟨φ,hφ,hD,fun hc hF => hL
    (sheet_level h.points hc hv hF h.active h.retained h.nested hk.le c)⟩

theorem Patch.dominates (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F)
    (hb : Portion Q l b) (hβ : 0<b) (hl : b<(partMeasure μ A).real Set.univ) :
    Dominates Q R l t (weights Q H R ω F t) (exponent μ Λ A D b F v) := by
  intro r E M hr hE hM
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨ψ,hψ,hH⟩ := extraction_of_frequently_atTop hh
  obtain ⟨φ,hφ,hD,_⟩ := (h.along hψ).trial (ht.comp hψ.tendsto_atTop) hv hf
    (hb.along hψ) hβ hl
  have hthin : Thin atTop ((Q ∘ ψ) ∘ φ) (r ∘ (ψ ∘ φ)) :=
    hr.comp (hψ.comp hφ).tendsto_atTop
  obtain ⟨i,hi⟩ := (hD hthin hE hM).exists
  exact hH (φ i) hi

end Orchard

end Directions
