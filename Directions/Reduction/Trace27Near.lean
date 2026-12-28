module

public import Directions.Reduction.Trace27Screen

/-!
# Uniformly small near-diagonal pair mass on each marked subfamily
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {S : Set (Measure ℝ)} {μ : Measure ℝ} {R C c ε δ h : ℝ}

def closePairs (h : ℝ) : Set (ℝ × ℝ) := {z | |z.1 - z.2| < h}

theorem closePairs_measurable (h : ℝ) : MeasurableSet (closePairs h) :=
  measurableSet_lt (show Measurable (fun z : ℝ × ℝ => |z.1 - z.2|) by fun_prop) measurable_const

def nearMass (h : ℝ) (μ : Measure ℝ) := (μ.prod μ).real (closePairs h)

def apartSquare (h : ℝ) (μ : Measure ℝ) (s : Set ℝ) :=
  (μ.prod μ).real ((s ×ˢ s) \ closePairs h)

theorem apartSquare_nn (h : ℝ) (μ : Measure ℝ) (s : Set ℝ) :
    0 ≤ apartSquare h μ s := measureReal_nonneg

theorem apartSquare_le (h : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Set ℝ) :
    apartSquare h μ s ≤ μ.real s ^ 2 := by
  rw [sq, ← measureReal_prod_prod]
  exact measureReal_mono sdiff_subset

theorem apartSquare_error (h : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s ^ 2 - apartSquare h μ s ≤ nearMass h μ := by
  rw [sq, ← measureReal_prod_prod, apartSquare,
    ← measureReal_sdiff sdiff_subset ((hs.prod hs).diff (closePairs_measurable _))]
  refine measureReal_mono ?_
  intro z hz
  by_contra he
  exact hz.2 ⟨hz.1, he⟩

theorem nearMass_bound [IsFiniteMeasure μ] (he : 0 ≤ ε)
    (hu : ∀ x y : ℝ, y - x < δ → μ.real (Ioc x y) ≤ ε)
    (hh : 2*h < δ) : nearMass h μ ≤ ε * mass μ := by
  have H (x : ℝ) : μ (Prod.mk x ⁻¹' closePairs h) ≤ ENNReal.ofReal ε := by
    have hsub : Prod.mk x ⁻¹' closePairs h ⊆ Ioc (x-h) (x+h) := by
      intro y hy
      change |x-y| < h at hy
      rw [abs_lt] at hy
      constructor <;> linarith [hy.1, hy.2]
    have h₁ := ENNReal.ofReal_le_ofReal (hu (x-h) (x+h) (by linarith))
    rw [Measure.real, ENNReal.ofReal_toReal (by finiteness)] at h₁
    exact (measure_mono hsub).trans h₁
  have h₂ : (μ.prod μ) (closePairs h) ≤ ENNReal.ofReal ε * μ univ := by
    rw [Measure.prod_apply (closePairs_measurable _), ← lintegral_const]
    exact lintegral_mono H
  have h₃ := ENNReal.toReal_mono (by finiteness) h₂
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal he] at h₃
  exact h₃

theorem marked_near (hs : TestedBox S R C) (hw : WindowScreen S)
    (p : CutPair) (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ marked S p c, ∀ h : ℝ, h < δ → nearMass h μ ≤ ε := by
  have hM := pairBound_pos C p
  obtain ⟨w, hw, hu⟩ := marked_diffuse hs hw p hc (ε / pairBound C p) (div_pos he hM)
  refine ⟨w/2, by positivity, ?_⟩
  intro μ hμ h hh
  have := (hs μ hμ.1).1
  have h₁ := nearMass_bound (div_pos he hM).le (hu μ hμ) (show 2*h < w by linarith)
  have h₂ := hs.mass_le hμ.1 (hc.trans_le hμ.2)
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (div_pos he hM).le).trans_eq
    (div_mul_cancel₀ ε hM.ne'))

end Trace
end Directions
