module

public import Directions.Reduction.CanopyUnit

/-!
# Simultaneous extraction of marked and unmarked measures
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

theorem eventually_select {X : Type*} [Nonempty X] {P : ℕ → X → Prop}
    (h : ∀ᶠ i in atTop, ∃ z, P i z) : ∃ f : ℕ → X, ∀ᶠ i in atTop, P i (f i) := by
  let f := fun i => if hi : ∃ z, P i z then Classical.choose hi else Classical.arbitrary X
  refine ⟨f,?_⟩
  filter_upwards [h] with i hi
  dsimp only [f]
  rw [dite_eq_left hi]
  exact Classical.choose_spec hi

theorem take_maximum (hn : ∀ᶠ i in atTop, (u i).im≠0)
    (hw : ∀ᶠ i in atTop, ∀ x∈R i, a i x≠0) (hb : ∀ᶠ i in atTop, b i≤(R i).card) :
    ∃ S : ℕ → Finset ℂ, (∀ᶠ i in atTop, (S i).card=b i) ∧
      ∀ᶠ i in atTop, Chosen (u i) (a i) (R i) (S i) := by
  have he : ∀ᶠ i in atTop, ∃ J, J.card=b i ∧ Chosen (u i) (a i) (R i) J := by
    filter_upwards [hn,hw,hb] with i hi ha hl using choose_maximum hi ha hl
  obtain ⟨S,hs⟩ := eventually_select he
  exact ⟨S,hs.mono fun _ hh => hh.1,hs.mono fun _ hh => hh.2⟩

theorem portion_fits (h : Cloud atTop Q R μ C α B) (hb : Portion Q b β)
    (hl : β < μ.real Set.univ) : ∀ᶠ i in atTop, b i≤(R i).card := by
  have hw := weight h
  filter_upwards [hb.eventually_lt hw hl] with i hi
  by_contra! hx
  exact (not_le_of_gt hi)
    (div_le_div_of_nonneg_right (by exact_mod_cast hx.le) (by positivity))

theorem along_weights (ha : Tracks atTop R (fun i => logWeight (Q i) (a i)) F)
    (hφ : StrictMono φ) :
    Tracks atTop (R ∘ φ) (fun i => logWeight ((Q ∘ φ) i) ((a ∘ φ) i)) F :=
  fun ε he => hφ.tendsto_atTop.eventually (ha ε he)

structure Split (Q R S : ℕ → Finset ℂ) (μ ν : Measure ℂ) (β C α B : ℝ) : Prop where
  finite : IsFiniteMeasure ν
  le : ν ≤ μ
  mass : ν.real Set.univ = β
  marked : Cloud atTop Q S ν C α B
  rest : Cloud atTop Q (fun i => R i \ S i) (μ-ν) C α B

variable [IsFiniteMeasure μ]

theorem Split.other (_h : Split Q R S μ ν β C α B) : IsFiniteMeasure (μ-ν) :=
  isFiniteMeasure_of_le _ Measure.sub_le

theorem mark (h : Cloud atTop Q R μ C α B)
    (hu : Tendsto u atTop (𝓝 v)) (hv : v.im≠0)
    (hw : ∀ᶠ i in atTop, ∀ x∈R i, a i x≠0)
    (hb : Portion Q b β) (hβ : 0<β) (hl : β<μ.real Set.univ) :
    ∃ (S : ℕ → Finset ℂ) (φ : ℕ → ℕ) (ν : Measure ℂ), StrictMono φ ∧
      Split (Q ∘ φ) (R ∘ φ) S μ ν β C α B ∧
      (∀ᶠ i in atTop, Chosen (u (φ i)) (a (φ i)) (R (φ i)) (S i)) ∧
      ∀ᶠ i in atTop, (S i).card=b (φ i) := by
  have hi := (Complex.continuous_im.tendsto v).comp hu
  have hn : ∀ᶠ i in atTop, (u i).im≠0 := hi.eventually (eventually_ne_nhds hv)
  obtain ⟨T,ht,hh⟩ := take_maximum hn hw (portion_fits h hb hl)
  obtain ⟨φ,ν,hφ,hν,hν',hm,hc,hc'⟩ :=
    split_picked (S:=T) h (hh.mono fun _ hh => hh.sub) (hb.transfer ht) hβ
  exact ⟨T ∘ φ,φ,ν,hφ,⟨hν,hν',hm,hc,hc'⟩,hφ.tendsto_atTop.eventually hh,
    hφ.tendsto_atTop.eventually ht⟩

end Canopy

end Directions
