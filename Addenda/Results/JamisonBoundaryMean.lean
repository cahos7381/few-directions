module

public import Directions.Rigidity.Mantle27BoundaryRule

/-!
# Selecting heights at almost every point of a real chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Mantle Set
open scoped Topology

theorem jamison_boundary_mean {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {u v : Ω → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {F : ℝ → ℝ} {U : Set ℝ} {D : ℝ → ℝ → ℝ}
    (hm : BoundaryMean ρ u v μ F U D) (hs : Sweep ρ u v)
    (hu : IsOpen U) (hb : volume U ≠ ⊤)
    (hf : Measurable F) (hi : Integrable F) {T : ℝ} (hT : 0 < T)
    (hd : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun s => D s h))
    (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) :
    ∀ᵐ s : ℝ, s ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ D s (h n) < (μ.rnDeriv volume s).toReal + 1/((n:ℝ)+1) :=
  hm.select hs hu hb hf hi hT hd hc

end Directions
