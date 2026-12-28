module

public import Directions.Reduction.BandGapAngularControl

/-!
# Passing a normalized affine cloud to a joint point and direction subsequence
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

variable {ψ : ℕ → ℕ} {F : ℕ → PlaneMap}

theorem affine_subsequence (h : AffineCloud Q ψ F μ C α) (hφ : StrictMono φ) :
    AffineCloud Q (ψ ∘ φ) (F ∘ φ) μ C α := by
  have hf := hφ.tendsto_atTop
  refine ⟨h.strict.comp hφ, fun i => h.nonempty (φ i), fun i => h.regular (φ i),
    fun i => h.isotropic (φ i), fun i => h.bounded (φ i), fun i => h.nochief (φ i),
    fun η hη => hf.eventually (h.direction η hη), h.probability, ?_, h.diffuse, h.graph,
    h.line, h.secants, ?_⟩
  · exact fun f hf' => (h.limit f hf').comp hf
  exact ⟨h.cloud.pos, h.cloud.exponent, h.cloud.size.comp hf,
    hf.eventually h.cloud.sub, h.cloud.count.along hf, hf.eventually h.cloud.bound,
    h.cloud.compact, fun f hf' => (h.cloud.weak f hf').comp hf⟩

theorem affine_angular_subsequence (h : AffineCloud Q ψ F μ C α) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧
      AffineCloud Q (ψ ∘ φ) (F ∘ φ) μ C α ∧ AngularControl (moved Q ψ F ∘ φ) μ Λ := by
  obtain ⟨φ,Λ,hφ,hl⟩ := direction_subsequence h.cloud.size h.direction
  have hh := affine_subsequence h hφ
  have := h.probability
  have := h.diffuse
  exact ⟨φ,Λ,hφ,hh,angular_control hh.cloud (fun i => (hh.regular i).gen)
    hh.nonempty hh.limit hl hh.line⟩

end BandGap

end Directions
