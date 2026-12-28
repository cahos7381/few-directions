module

public import Directions.Reduction.CanopyPeak

/-!
# Uniform exponential upper bound on a fixed closed disk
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

def Roof (Q : ℕ → Finset ℂ) (b r : ℕ → ℕ) (E t M : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ w : ℂ, ‖w-I‖≤t →
    Ceiling (Q i).card (b i) (r i) E w (cubic (Q i) w) (Q i) M

theorem roof (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hb : Portion Q b β) (hβ : 0<β) (hl : β<1)
    (ht : Thin atTop Q r) (hE : 0≤E)
    (hn : ∀ v : ℂ, ‖v-I‖≤t → v.im≠0)
    (hu : ∀ {P S : ℕ → Finset ℂ} {ν : Measure ℂ} [IsFiniteMeasure ν],
      Cloud atTop P S ν C α B → ν.real Set.univ=β →
        ∀ v : ℂ, ‖v-I‖≤t → value ν v (cubicField μ Λ v)<M) :
    Roof Q b r E t M := by
  by_contra hf
  unfold Roof at hf
  push Not at hf
  obtain ⟨ψ,hψ,hh⟩ := extraction_of_frequently_atTop hf
  choose w hw hf' using hh
  obtain ⟨v,hv,τ,hτ,huv⟩ := (isCompact_closedBall I t).tendsto_subseq
    (x:=w) (fun i => by rw [Metric.mem_closedBall,dist_eq_norm];exact hw i)
  rw [Metric.mem_closedBall,dist_eq_norm] at hv
  have hk := hψ.comp hτ
  obtain ⟨φ,S,ν,c,hφ,hs,_,hU,_⟩ := cubic_trial (along h hk) (line_along hd hk) huv
    (hn v hv) (hb.along hk) hβ hl
  have := hs.finite
  have hthin : Thin atTop ((Q ∘ (ψ ∘ τ)) ∘ φ) (r ∘ ((ψ ∘ τ) ∘ φ)) :=
    ht.comp (hk.comp hφ).tendsto_atTop
  obtain ⟨i,hi⟩ := (hU hthin hE (hu hs.marked hs.mass v hv)).exists
  exact hf' (τ (φ i)) hi

theorem uniform_roof (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hp : ∀ y, U μ I p ≤ U μ I y) (he : 0<ε) :
    ∃ t δ : ℝ, 0<t ∧ t<1 ∧ 0<δ ∧
      ∀ {β E : ℝ} {b r φ : ℕ → ℕ}, 0<β → β<δ → Portion Q b β →
      StrictMono φ → Thin atTop (Q ∘ φ) r → 0≤E →
        Roof (Q ∘ φ) (b ∘ φ) r E t (β*(cubicField μ Λ I p+3*ε)) := by
  obtain ⟨t,ht,hti,hh⟩ := disk_field h hd hp he
  obtain ⟨δ,hδ,hu⟩ := small_upper (C:=C) (α:=α) B (isCompact_closedBall I t) he
  refine ⟨t,min δ 1,ht,hti,lt_min hδ one_pos,?_⟩
  intro β E b r φ hβ hl hb hφ hr hE
  apply roof (along h hφ) (line_along hd hφ) (hb.along hφ) hβ
    (lt_min_iff.mp hl).2 hr hE (fun v hv => (hh v hv).1)
  intro P S ν hν hk hm v hv
  obtain ⟨hn,hf⟩ := hh v hv
  have hs := hu hk (hm.trans_lt (lt_min_iff.mp hl).1) v
    (by rwa [Metric.mem_closedBall,dist_eq_norm]) hn
  have hl' : ∀ z : ℂ, ‖z‖≤B → U ν v z + cubicField μ Λ v z ≤
      cubicField μ Λ I p + 2*ε :=
    fun z hz => by linarith only [hf z, hs z hz]
  apply lt_of_le_of_lt (upper_score hk hn (cubic_continuous h Λ hn) hl')
  rw [hm]
  exact mul_lt_mul_of_pos_left (by linarith) hβ

end Canopy

end Directions
