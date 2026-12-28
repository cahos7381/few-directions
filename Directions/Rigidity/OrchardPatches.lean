module

public import Directions.Rigidity.OrchardHarmonic

/-!
# Data for a signed Hankel matrix with an analytic external field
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

structure Patch (Q H R : ℕ → Finset ℂ) (μ Λ : Measure ℂ)
    (A D : ℂ → ℝ) (ω : ℕ → ℂ → ℂ) (C α B : ℝ) : Prop where
  positive : 0<B
  points : Cloud atTop Q Q μ C α B
  law : ArcLimit Q Λ
  active : Fraction μ A
  retained : Fraction μ D
  domain : Cloud atTop Q R (partMeasure μ A) C α B
  cover : Cloud atTop Q H (partMeasure μ D) C α B
  order : ∀ᶠ i in atTop, R i ⊆ H i
  phase : ∀ᶠ i in atTop, ∀ x∈R i, ‖ω i x‖=1

def weights (Q H R : ℕ → Finset ℂ) (ω : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (t : ℕ → ℂ) :=
  fun i => signed (Q i) (H i) (R i) (ω i) F (t i)

theorem Patch.along (h : Patch Q H R μ Λ A D ω C α B) (hφ : StrictMono φ) :
    Patch (Q ∘ φ) (H ∘ φ) (R ∘ φ) μ Λ A D (ω ∘ φ) C α B :=
  ⟨h.positive,Canopy.along h.points hφ,h.law.along hφ,h.active,h.retained,
    Canopy.along h.domain hφ,Canopy.along h.cover hφ,hφ.tendsto_atTop.eventually h.order,
    hφ.tendsto_atTop.eventually h.phase⟩

theorem Patch.nonzero (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (F : ℂ → ℂ) :
    ∀ᶠ i in atTop, ∀ x∈R i, weights Q H R ω F t i x≠0 := by
  have hn : ∀ᶠ i in atTop, (t i).im≠0 :=
    ((continuous_im.tendsto v).comp ht).eventually (eventually_ne_nhds hv)
  filter_upwards [h.phase,hn] with i hi hu x hx using signed_ne hu (hi x hx)

variable [IsFiniteMeasure μ]

theorem Patch.nested (h : Patch Q H R μ Λ A D ω C α B) :
    partMeasure μ A ≤ partMeasure μ D := by
  have := isFiniteMeasure_of_le _ h.active.part_le
  have := isFiniteMeasure_of_le _ h.retained.part_le
  exact averages h.cover h.order h.domain.weak

theorem Patch.approx (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F) :
    Continuous (sheet μ Λ A D F v) ∧
      Tracks atTop R (fun i => logWeight (Q i) (weights Q H R ω F t i))
        (sheet μ Λ A D F v) := by
  have := isFiniteMeasure_of_le _ h.active.part_le
  have := isFiniteMeasure_of_le _ h.retained.part_le
  exact ⟨signed_continuous h.cover h.domain _ hv (continuous_re.comp hf),
    signed_tracks h.cover h.domain h.law ht hv h.phase (continuous_re.comp hf)
      (Eventually.of_forall fun _ _ _ => rfl)⟩

end Orchard

end Directions
