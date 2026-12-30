/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailMeasurable

/-!
# Excluding a number-field row in a stationary process
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → Grid ℤ}
  {v u : Ω → ℤ → ℝ} {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}

theorem read_up {G : Grid ℤ} {V U : ℤ → ℝ} {k N M : ℕ} {w : Window}
    (h : readable σ G V U k N w) (hle : N ≤ M) : readable σ G V U k M w := by
  intro i j l hi hj hl hd r hr
  obtain ⟨a,b,ha,hb,he⟩ := h i j l hi hj hl hd r hr
  exact ⟨a,b,outside_mono ha hle,outside_mono hb hle,he⟩

/-- Ignore permanently unreadable windows. This permits events to be measured
before any choice of a field-valued representation of a random sample. -/
def temporary (σ : K →ₐ[ℚ] ℝ) (g : Ω → Grid ℤ) (v u : Ω → ℤ → ℝ)
    (k N : ℕ) (w : Window) : Set Ω :=
  reject σ g v u k N w ∩ {ω | ∃ M, readable σ (g ω) (v ω) (u ω) k M w}

theorem Process.temporary_stat (h : Process μ g v u) (σ : K →ₐ[ℚ] ℝ) (k N : ℕ) :
    Stationary μ (temporary σ g v u k N) := by
  refine ⟨fun w => ((h.stationary σ k N).sets w).inter
    (some_set fun M => h.read_set σ k M w), fun p => ?_⟩
  obtain ⟨f,hf,hm⟩ := h.move p
  refine ⟨f,hf,?_⟩
  filter_upwards [hm] with ω hw w
  obtain ⟨e,s,b,he⟩ := hw
  exact and_congr (not_congr (he.read_iff ..)) (exists_congr fun M => he.read_iff σ k M w)

variable [IsFiniteMeasure μ]

theorem Process.rare (h : Process μ g v u) (σ : K →ₐ[ℚ] ℝ) :
    ∀ᵐ ω ∂μ, ∀ (Q : ℤ → K × K) (C : Chart) (t : ℂ),
      Represents σ Q (v ω) (u ω) C t → Rare (g ω) Q := by
  have he : ∀ᵐ ω ∂μ, ∀ (c k q : ℕ), ∃ N, ∀ᶠ r in atTop,
      q*hits (temporary σ g v u k N) (box (c*r)) ω < r^2 := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun k => ae_all_iff.mpr fun q => ?_
    apply ae_sparse (h.temporary_stat σ k) _ _ q c
    · intro i j hij ω hw
      exact ⟨fun h' => hw.1 (read_up h' hij),hw.2⟩
    apply Eventually.of_forall
    intro ω
    by_cases hb : ∃ M, readable σ (g ω) (v ω) (u ω) k M 0
    · obtain ⟨M,hM⟩ := hb
      filter_upwards [eventually_ge_atTop M] with N hN hw
      exact hw.1 (read_up hM hN)
    exact Eventually.of_forall fun N hN => hb hN.2
  filter_upwards [he] with ω hω Q C t hr c k q
  obtain ⟨N,hN⟩ := hω c k q
  refine ⟨N,?_⟩
  filter_upwards [hN] with r hh
  apply lt_of_le_of_lt _ hh
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨hw,hn⟩ := mem_filter.mp hw
  obtain ⟨M,hM⟩ := (eventual_fits Q (g ω) k w).exists
  exact mem_filter.mpr ⟨hw,fun he => hn ((hr.read ..).mpr he),M,(hr.read ..).mp hM⟩

theorem Process.exclude (h : Process μ g v u) (σ : K →ₐ[ℚ] ℝ) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℤ → ℝ) (Q : ℤ → K × K) (C : Chart) (t : ℂ),
      RankInput (g ω) (v ω) (u ω) τ →
      Represents σ Q (v ω) (u ω) C t →
      FiniteLimits Q → ArchLimits Q σ → False := by
  filter_upwards [h.rare σ] with ω hω τ Q C t hi hr hf ha
  exact hi.contra_limits (exhausts_exterior Q) ((hω Q C t hr).scarce (hr.free hi)) hf ha C hr.onSet

end Directions.BandGap.Lift.Tail
