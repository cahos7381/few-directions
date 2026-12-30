/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeLaw

public import Lift30.Fields.LatticeSweep

/-!
# Normalized limits imply the deterministic arithmetic contradiction
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Directions.LatticeGap

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ} {Q : ℤ → K × K}

/-- Two-sided convergence along integer ranks. -/
def UnitGrowth (f : ℤ → ℝ) := Tendsto (fun i => f i / (i:ℝ)) cofinite (𝓝 1)

theorem UnitGrowth.bounds {f : ℤ → ℝ} (h : UnitGrowth f) :
    ∃ b : ℝ, (∀ i, |f i| ≤ 2*|(i:ℝ)|+b) ∧ (∀ i : ℤ, |(i:ℝ)| ≤ 2*|f i|+b) := by
  have he : ∀ᶠ i : ℤ in cofinite, |f i| ≤ 2*|(i:ℝ)| ∧ |(i:ℝ)| ≤ 2*|f i| := by
    filter_upwards [h.eventually (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)
      (show (1:ℝ) < 2 by norm_num))] with i hi
    have hn : (i:ℝ) ≠ 0 := by
      intro hn
      have hw := hi.1
      norm_num [hn] at hw
    have hlo : 1/2 < |f i| / |(i:ℝ)| := by
      rw [← abs_div]
      exact hi.1.trans_le (le_abs_self _)
    have hhi : |f i| / |(i:ℝ)| < 2 := by
      rw [← abs_div, abs_of_pos (show 0 < f i / (i:ℝ) from (by norm_num : (0:ℝ) < 1/2).trans hi.1)]
      exact hi.2
    exact ⟨((div_lt_iff₀ (abs_pos.mpr hn)).mp hhi).le,
      by linarith only [(lt_div_iff₀ (abs_pos.mpr hn)).mp hlo]⟩
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp he).image
    (fun i => max |f i| |(i:ℝ)|)).bddAbove
  have hb' (i : ℤ) : (|f i| ≤ 2*|(i:ℝ)| ∧ |(i:ℝ)| ≤ 2*|f i|) ∨
      (|f i| ≤ b ∧ |(i:ℝ)| ≤ b) := by
    by_cases hi : |f i| ≤ 2*|(i:ℝ)| ∧ |(i:ℝ)| ≤ 2*|f i|
    · exact Or.inl hi
    exact Or.inr (max_le_iff.mp (hb ⟨i,hi,rfl⟩))
  refine ⟨max b 0,?_,?_⟩
  · intro i
    rcases hb' i with hi|hi
    · exact hi.1.trans (le_add_of_nonneg_right (le_max_right ..))
    exact (hi.1.trans (le_max_left ..)).trans (le_add_of_nonneg_left (by positivity))
  intro i
  rcases hb' i with hi|hi
  · exact hi.2.trans (le_add_of_nonneg_right (le_max_right ..))
  exact (hi.2.trans (le_max_left ..)).trans (le_add_of_nonneg_left (by positivity))

def FiniteLimits (Q : ℤ → K × K) : Prop :=
  ∀ v : Place K, ∃ b : NNReal, ∃ hb : 1 < b, ∃ μ : ProbabilityMeasure (ℝ × ℝ),
    Tendsto (rankLaw (fun i => (v.adicAbv hb (Q i).1,v.adicAbv hb (Q i).2))) atTop (𝓝 μ)

def ArchLimits (Q : ℤ → K × K) (σ : K →ₐ[ℚ] ℝ) : Prop :=
  ∀ τ ∈ others σ, ∃ μ : ProbabilityMeasure (ℂ × ℂ),
    Tendsto (rankLaw (fun i => (τ (Q i).1,τ (Q i).2))) atTop (𝓝 μ)

theorem FiniteLimits.tight (h : FiniteLimits Q) (N : ℕ) : FiniteTight ranks Q N := by
  apply finite_tight_of_abv
  intro v _
  obtain ⟨b,hb,μ,ht⟩ := h v
  exact ⟨b,hb,tight_of_rankLaw ht (g := fun z => max z.1 z.2)
    (continuous_fst.max continuous_snd)⟩

theorem ArchLimits.tight (h : ArchLimits Q σ) : ArchTight ranks Q σ := by
  intro τ hτ
  obtain ⟨μ,ht⟩ := h τ hτ
  exact tight_of_rankLaw ht (g := fun z => max ‖z.1‖ ‖z.2‖)
    (continuous_fst.norm.max continuous_snd.norm)

end Directions.LatticeGap

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap

variable {g : Grid ℤ} {v u τ : ℤ → ℝ}

theorem RankInput.of_limits (hv : ∀ i, |v i| ≤ 1) (hi : Function.Injective v)
    {ν : ProbabilityMeasure ℝ} [NullSingletonClass (ν : Measure ℝ)]
    (hν : Tendsto (rankLaw v) atTop (𝓝 ν)) (hu : UnitGrowth u) (hτ : UnitGrowth τ)
    (hh : ∀ i k, i ≠ k → u k - u i = τ (g.hit i k)*(v k - v i))
    (hm : ∀ j i, |g.rank j i - i| ≤ |j|+1)
    (hg : ∃ B : ℕ, ∀ r : ℕ, LineBound ((ranks r).image (point v u)) B) : RankInput g v u τ := by
  obtain ⟨b,hb,_⟩ := hu.bounds
  obtain ⟨d,_,hd⟩ := hτ.bounds
  exact ⟨hv,hi,diffuse_of_rankLaw hν,⟨b,hb⟩,⟨d,hd⟩,hh,hm,hg⟩

theorem RankInput.contra_limits {K : Type*} [Field K] [NumberField K]
    {σ : K →ₐ[ℚ] ℝ} {Q : ℤ → K × K} (h : RankInput g v u τ)
    (he : Exhausts (fun N i => Exterior N (Q i)))
    (hs : Scarce g (fun N i => Exterior N (Q i)))
    (hf : FiniteLimits Q) (ha : ArchLimits Q σ)
    (C : Chart) (hr : ∀ r : ℕ, C.onSet σ Q (point v u) (ranks r)) : False :=
  h.contra he hs hf.tight ha.tight C hr

end Directions.BandGap.Lift.Tail
