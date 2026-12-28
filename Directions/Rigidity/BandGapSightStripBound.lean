module

public import Directions.Rigidity.BandGapSightStrip

/-!
# The narrow strip is covered by the two observer sides
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


theorem tube_radius {I : XInterval} (hx : x ∈ xInterval I) :
    ∃ u : ℝ, 0 < u ∧ ∀ y : ℝ, |y-x| ≤ u → y ∈ xInterval I := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds
    (show x ∈ Set.Ioo (I.1:ℝ) (I.2:ℝ) from hx))
  refine ⟨δ/2,by positivity,fun y hy => he ?_⟩
  rw [Metric.mem_ball,Real.dist_eq]
  linarith

theorem strip_bound (μ : Measure ℂ) [IsFiniteMeasure μ] {I : XInterval}
    (hq : OnSlope p v q) (hs : 0 < s) (hu : u ≤ |q.re-p.re|/2)
    (hi : ∀ y : ℝ, |y-p.re| ≤ u → y ∈ xInterval I) :
    μ.real (nearStrip p v u s) ≤
      totalWindow (observerWindow μ q I v) (4/|q.re-p.re| * s) := by
  unfold totalWindow observerWindow
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  intro z hz
  have hx : z ∈ xTube I := hi _ hz.1
  have hv := abs_le.mp (strip_slope hq hs hu hz)
  rcases le_total v (slope q z) with hl|hr
  · exact Or.inl ⟨hx,show slope q z ∈ Set.Icc v (v+4/|q.re-p.re| * s) from
      ⟨hl,by linarith⟩⟩
  exact Or.inr ⟨hx,show slope q z ∈ Set.Icc (v-4/|q.re-p.re| * s) v from
    ⟨by linarith,hr⟩⟩

end BandGap

end Directions
