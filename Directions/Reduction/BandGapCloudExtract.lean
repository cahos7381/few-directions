module

public import Directions.Reduction.BandGapCloudTail

/-!
# Extracting the normalized cloud from arbitrary finite configurations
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

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- No weak convergence, atoms, diameter, or generic-coordinate condition is assumed. -/
theorem affine_cloud (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ : Measure ℂ) (C α : ℝ),
      AffineCloud P φ F μ C α := by
  obtain ⟨ψ,G,hψ,hp,hr,hi,hb,hc'⟩ := affine_tail hg hsize hc hm
  have hs (i : ℕ) : (↑(moved P ψ G i) : Set ℂ) ⊆ Metric.closedBall (0:ℂ) 512 := by
    intro p h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb i p h
  obtain ⟨σ,μ,hσ,hμ,hl⟩ := empirical_subsequence hp (isCompact_closedBall _ _) hs
  let φ := ψ ∘ σ
  let F := G ∘ σ
  have hφ : StrictMono φ := hψ.comp hσ
  have hsize' := moved_size F hφ hsize
  have hm' := moved_directions F hφ hm
  have hp' (i) : (moved P φ F i).Nonempty := hp (σ i)
  have hr' (i) : Regular (moved P φ F i) := hr (σ i)
  have hi' (i) : Isotropic (moved P φ F i) := hi (σ i)
  have hc'' (i) : ¬ Chief (moved P φ F i) 2 := hc' (σ i)
  have hl' : EmpiricalLimit (moved P φ F) μ := hl
  obtain ⟨C,α,hw⟩ := normalized_cloud hl' hp' hi' hr' hsize' hc'' hm'
  obtain ⟨hd,ho,hn,hsec⟩ := radius_control hl' hp' hi' hr' hsize' hc'' hm'
  exact ⟨φ,F,μ,C,α,hφ,hp',hr',hi',fun i => hb (σ i),hc'',hm',hμ,hl',hd,ho,hn,hsec,hw⟩

end BandGap

end Directions
