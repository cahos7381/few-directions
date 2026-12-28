module

public import Directions.Reduction.CanopyPlateau

/-!
# A common center or a potential level of positive mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

open Wiring Canopy HarmonicView

theorem jamison_marked_limit [IsFiniteMeasure μ]
    (h : Cloud atTop Q R μ C α B) (hs : ∀ᶠ i in atTop, S i ⊆ R i)
    (hb : Portion Q (fun n => (S n).card) β) (hβ : 0<β) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℂ), StrictMono φ ∧
      Split (Q ∘ φ) (R ∘ φ) (S ∘ φ) μ ν β C α B := by
  obtain ⟨φ,ν,hφ,hν,hl,hm,hs',ht⟩ := split_picked h hs hb hβ
  exact ⟨φ,ν,hφ,hν,hl,hm,hs',ht⟩

theorem jamison_cubic_plateau [IsProbabilityMeasure μ]
    (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hv : v.im≠0)
    (hβ : 0<β) (hl : β<1) (hm : Λ.real Set.univ + β < 3/2) :
    ∃ (ν : Measure ℂ) (a : ℝ), ν≤μ ∧ ν.real Set.univ=β ∧
      0 < (μ-ν) {x | U (μ+(μ-ν)+(μ-ν)) v x=a} :=
  plateau h hd hg hv hβ hl hm

theorem jamison_cubic_center [IsProbabilityMeasure μ]
    (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hc : Clear μ) :
    Λ.real Set.univ=3/2 ∧ ∃ p∈live μ, Λ = ENNReal.ofReal (3/2) • visible μ p ∧
      (∀ v : ℂ, v.im≠0 → ∀ q : ℂ, U μ v p ≤ U μ v q) ∧ Trace.MatrixMinimum (centered μ p) :=
  central h hd hg hc

theorem jamison_sharp_active (h : SharpCloud Q μ C α)
    (hd : AngularControl Q μ Λ) (hc : Clear μ) :
    Central μ Λ ∧ Λ ≪ pairAngles μ ∧ active μ Λ=Λ ∧ NullSingletonClass Λ := by
  have := h.probability
  have hh := central h.cloud hd.law (Eventually.of_forall h.regular) hc
  exact ⟨hh,fully_active hd hh⟩

end Directions
