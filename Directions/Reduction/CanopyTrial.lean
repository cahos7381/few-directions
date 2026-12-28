module

public import Directions.Reduction.CanopyDecisions

/-!
# Hankel estimates along an extracted maximizer, with explicit level requirement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}

def Ordered (μ ν : Measure ℂ) (v : ℂ) (F : ℂ → ℝ) (c : ℝ) : Prop :=
  (∀ x∈live ν, barrier ν v F x ≤ c) ∧
  ∀ y∈live (μ-ν), c ≤ barrier ν v F y

def Level (μ ν : Measure ℂ) (v : ℂ) (F : ℂ → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ y ∂(μ-ν), barrier ν v F y ≠ c

def Attained (Q R : ℕ → Finset ℂ) (b : ℕ → ℕ) (u : ℕ → ℂ)
    (a : ℕ → ℂ → ℂ) (d : ℝ) : Prop :=
  ∃ (r : ℕ → ℕ) (E : ℝ), Thin atTop Q r ∧ 0≤E ∧ ∀ M : ℝ, M<d →
    ∀ᶠ i in atTop, Reaches (Q i).card (b i) (r i) E (u i) (a i) (R i) M

def Dominates (Q R : ℕ → Finset ℂ) (b : ℕ → ℕ) (u : ℕ → ℂ)
    (a : ℕ → ℂ → ℂ) (d : ℝ) : Prop :=
  ∀ {r : ℕ → ℕ} {E M : ℝ}, Thin atTop Q r → 0≤E → d<M →
    ∀ᶠ i in atTop, Ceiling (Q i).card (b i) (r i) E (u i) (a i) (R i) M

variable [IsFiniteMeasure μ]

theorem trial (h : Cloud atTop Q R μ C α B)
    (hu : Tendsto u atTop (𝓝 v)) (hv : v.im≠0)
    (hw : ∀ᶠ i in atTop, ∀ x∈R i, a i x≠0)
    (ha : Tracks atTop R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hb : Portion Q b β) (hβ : 0<β) (hl : β<μ.real Set.univ) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → Finset ℂ) (ν : Measure ℂ) (c : ℝ), StrictMono φ ∧
      Split (Q ∘ φ) (R ∘ φ) S μ ν β C α B ∧ Ordered μ ν v F c ∧
      Dominates (Q ∘ φ) (R ∘ φ) (b ∘ φ) (u ∘ φ) (a ∘ φ) (value ν v F) ∧
      (Level μ ν v F c →
        Attained (Q ∘ φ) (R ∘ φ) (b ∘ φ) (u ∘ φ) (a ∘ φ) (value ν v F)) := by
  obtain ⟨S,φ,ν,hφ,hs,hm,hb'⟩ := mark h hu hv hw hb hβ hl
  have := hs.finite
  have := hs.other
  have hn : ν≠0 := by
    intro he
    have hq := hs.mass
    simp [he] at hq
    exact hβ.ne hq
  have huv := hu.comp hφ.tendsto_atTop
  have hr := (along h hφ).sub
  have ht := along_weights ha hφ
  obtain ⟨c,hx,hy⟩ := Fekete.threshold hs.marked hs.rest hr huv hv hm ht hf hn
  refine ⟨φ,S,ν,c,hφ,hs,⟨hx,hy⟩,?_,?_⟩
  · intro r E M hr' he hM
    exact jamison_hankel_ceiling hs.marked hr huv hv hm hb' ht hf he hr' hM
  intro hke
  have hk : ∀ᵐ y ∂(μ-ν), c < barrier ν v F y := by
    filter_upwards [live_ae (μ-ν),hke] with y hl' hy'
    exact lt_of_le_of_ne (hy y hl') (Ne.symm hy')
  exact jamison_hankel_witness hs.marked hr huv hv hm hb' ht hf hs.rest hx hk

end Canopy

end Directions
