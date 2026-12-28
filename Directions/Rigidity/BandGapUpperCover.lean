module

public import Directions.Rigidity.BandGapCauchyLimit

/-!
# Besicovitch covers of the points with a fixed positive upper density
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


variable {S T : Set ℂ} {n : ℕ}


/-- A fixed positive lower bound on the mass/radius ratio at arbitrarily small radii. -/
def heavySites (μ : Measure ℂ) (A : ℝ) :=
  {z : ℂ | ∃ᶠ r : ℝ in 𝓝[>] 0, r ≤ A * μ.real (closedBall z r)}

theorem heavy_cover (μ : Measure ℂ) [IsFiniteMeasure μ] (A : ℝ) (hR : 0 < R)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (t : Set ℂ) (r : ℂ → ℝ), t.Countable ∧
      (∀ x ∈ t, 0 < r x ∧ r x < R ∧ r x ≤ A * μ.real (closedBall x (r x))) ∧
      (heavySites μ A ⊆ ⋃ x : t, closedBall x.val (r x.val)) ∧
      (∑' x : t, μ (closedBall x.val (r x.val))) ≤ μ (heavySites μ A) + δ := by
  let f := fun x : ℂ => {s : ℝ | 0 < s ∧ s < R ∧ s ≤ A * μ.real (closedBall x s)}
  have hf : ∀ x ∈ heavySites μ A, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    have ht : ∃ᶠ r : ℝ in 𝓝[>] 0, r ≤ A * μ.real (closedBall x r) := hx
    obtain ⟨s,hs,h₁,h₂⟩ := (ht.and_eventually
      (Ioo_mem_nhdsGT (lt_min hR hδ))).exists
    exact ⟨s,⟨h₁,(lt_min_iff.mp h₂).1,hs⟩,h₁,(lt_min_iff.mp h₂).2⟩
  obtain ⟨t,r,ht,_,hr,hc,hs⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ hδ f (heavySites μ A) hf
  rw [Set.biUnion_eq_iUnion] at hc
  exact ⟨t,r,ht,hr,hc,hs⟩

end BandGap

end Directions
