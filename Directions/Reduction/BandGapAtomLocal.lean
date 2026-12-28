module

public import Directions.Reduction.BandGapAtomPoint

/-!
# A shared anti-concentration scale on any compact set without point masses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

def byTarget (S : Set ℂ) (R : ℝ) (x : ℂ) := ∃ z ∈ S, dist x z < R

def LocalCoarse (P : Finset ℂ) (S : Set ℂ) (R ε : ℝ) : Prop :=
  ∀ x ∈ P, byTarget S R x → (1-ε) * P.card ≤ (P.filter (fun z => R ≤ ‖z-x‖)).card

theorem local_scale (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    {S : Set ℂ} (hk : IsCompact S) (hm : ∀ p ∈ S, μ {p} = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, LocalCoarse (P i) S R ε := by
  by_contra h
  have hbad (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ ¬ LocalCoarse (P i) S (grain k) ε := by
    have hf : ¬ ∀ᶠ i in atTop, LocalCoarse (P i) S (grain k) ε :=
      fun hx => h ⟨_,(grain_range k).1,hx⟩
    exact (frequently_atTop.mp (not_eventually.mp hf)) k
  choose φ hφ hg using hbad
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  unfold LocalCoarse at hg
  push Not at hg
  choose x _ hx hfail using hg
  unfold byTarget at hx
  choose z hz hclose using hx
  obtain ⟨p,hp',ψ,hψ,hzlim⟩ := hk.tendsto_subseq hz
  have hr := grain_limit.comp hψ.tendsto_atTop
  have hxlim : Tendsto (x ∘ ψ) atTop (𝓝 p) := near_tendsto hzlim hr (fun i => hclose _)
  have hl' : EmpiricalLimit (fun i => P (φ (ψ i))) μ :=
    fun f hc => ((hl f hc).comp hlim).comp hψ.tendsto_atTop
  exact no_local_failure hl' (fun i => hp (φ (ψ i))) hxlim hr he (hm p hp')
    (fun i => hfail (ψ i))

end BandGap

end Directions
