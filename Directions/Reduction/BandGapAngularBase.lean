module

public import Directions.Reduction.BandGapCloudReduction
public import Directions.Reduction.FrostUniform

/-!
# Direction measures and subsequences of sharp clouds
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- Directions weighted by the inverse number of sample points, not directions. -/
def DirectionLimit (Q : ℕ → Finset ℂ) (Λ : Measure ℂ) :=
  ∀ f : ℂ → ℝ, Continuous f → Tendsto
    (fun i => Frost.average (Q i).card (codes (Q i)) f) atTop (𝓝 (∫ d, f d ∂Λ))

def directionRatio (P : Finset ℂ) : ℝ := (codes P).card / (P.card:ℝ)

def visible (μ : Measure ℂ) (p : ℂ) := Measure.map (fun q => code (q-p)) μ

def pairAngles (μ : Measure ℂ) :=
  Measure.map (fun e : ℂ × ℂ => code (e.2-e.1)) (μ.prod μ)

theorem sharp_subsequence (h : SharpCloud Q μ C α) (hφ : StrictMono φ) :
    SharpCloud (Q ∘ φ) μ C α := by
  have hf := hφ.tendsto_atTop
  refine ⟨fun i => h.large (φ i), fun i => h.regular (φ i), fun i => h.isotropic (φ i),
    fun i => h.bounded (φ i), fun i => h.sharp (φ i), fun i => h.outside (φ i),
    fun i => h.nochief (φ i), h.probability, ?_, h.diffuse, h.graph, h.line,
    h.secants, ?_⟩
  · exact fun f hf' => (h.limit f hf').comp hf
  exact ⟨h.cloud.pos, h.cloud.exponent, h.cloud.size.comp hf,
    hf.eventually h.cloud.sub, h.cloud.count.along hf, hf.eventually h.cloud.bound,
    h.cloud.compact, fun f hf' => (h.cloud.weak f hf').comp hf⟩

theorem cloud_codes_nonempty (h : SharpCloud Q μ C α) (i : ℕ) :
    (codes (Q i)).Nonempty := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) (h.large i))
  exact ⟨_, code_sub_mem hp hq hne⟩

theorem directionRatio_range (h : SharpCloud Q μ C α) (i : ℕ) :
    directionRatio (Q i) ∈ Set.Icc (0:ℝ) (3/2) := by
  have hp : (0:ℝ) < (Q i).card := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1152000000) (h.large i)
  have hm : 2 * ((lines (Q i)).card:ℝ) + 3 < 3 * (Q i).card := by exact_mod_cast h.sharp i
  rw [card_lines] at hm
  rw [directionRatio, Set.mem_Icc, div_le_iff₀ hp]
  exact ⟨by positivity, by linarith⟩

end BandGap

end Directions
