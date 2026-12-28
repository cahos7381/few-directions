module

public import Directions.Reduction.CanopyLevels

/-!
# A lower witness on every sufficiently small fixed size fraction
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
open Bearing
variable [IsProbabilityMeasure μ] {p : ℂ} {t : ℝ}

theorem cubic_trial (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hu : Tendsto u atTop (𝓝 v)) (hv : v.im≠0)
    (hb : Portion Q b β) (hβ : 0<β) (hl : β<1) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → Finset ℂ) (ν : Measure ℂ) (c : ℝ), StrictMono φ ∧
      Split (Q ∘ φ) (Q ∘ φ) S μ ν β C α B ∧ Ordered μ ν v (cubicField μ Λ v) c ∧
      Dominates (Q ∘ φ) (Q ∘ φ) (b ∘ φ) (u ∘ φ)
        (fun i => cubic (Q (φ i)) (u (φ i))) (value ν v (cubicField μ Λ v)) ∧
      (Clear μ → Attained (Q ∘ φ) (Q ∘ φ) (b ∘ φ) (u ∘ φ)
        (fun i => cubic (Q (φ i)) (u (φ i))) (value ν v (cubicField μ Λ v))) := by
  have hn : ∀ᶠ i in atTop, (u i).im≠0 :=
    ((Complex.continuous_im.tendsto v).comp hu).eventually (eventually_ne_nhds hv)
  obtain ⟨φ,S,ν,c,hφ,hs,ho,hU,hL⟩ := trial (a:=fun i => cubic (Q i) (u i)) h hu hv
    (hn.mono fun _ hi x _ => cubic_ne hi _ x)
    (cubic_tracks h hd hu hv) (cubic_continuous h _ hv) hb hβ (by simpa)
  refine ⟨φ,S,ν,c,hφ,hs,ho,hU,fun hc => hL ?_⟩
  exact cubic_level h hc hv hs.le c

theorem peak (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hc : Clear μ) (hv : v.im≠0) (hx : x∈live μ) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {β : ℝ} {b : ℕ → ℕ}, 0<β → β<δ → Portion Q b β →
      ∃ (φ r : ℕ → ℕ) (E : ℝ), StrictMono φ ∧ Thin atTop (Q ∘ φ) r ∧ 0≤E ∧
        ∀ᶠ i in atTop, Reaches (Q (φ i)).card (b (φ i)) (r i) E v
          (cubic (Q (φ i)) v) (Q (φ i)) (β*(cubicField μ Λ v x - 2*ε)) := by
  obtain ⟨δ,hδ,hδ'⟩ := near_score h hv (cubic_continuous h Λ hv) hx he
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro β b hβ hlt hb
  obtain ⟨φ,S,ν,c,hφ,hs,ho,_,hL⟩ := cubic_trial h hd tendsto_const_nhds hv
    hb hβ (lt_min_iff.mp hlt).2
  have := hs.finite
  have hu := hδ' hs.le (hs.mass.trans_lt (lt_min_iff.mp hlt).1) hs.marked
    (fun z hz y hy => (ho.1 z hz).trans (ho.2 y hy))
  rw [hs.mass] at hu
  obtain ⟨r,E,ht,hE,hr⟩ := hL hc
  refine ⟨φ,r,E,hφ,ht,hE,hr _ (lt_of_lt_of_le ?_ hu)⟩
  exact mul_lt_mul_of_pos_left (by linarith) hβ

end Canopy

end Directions
