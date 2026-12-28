module

public import Directions.Reduction.Trace27Conclusion
public import Directions.Reduction.LoomLocalGlobal
public import Directions.Conic.PencilAll

/-!
# A local block of crossing ranks for a closed slope interval
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Wiring Wiring.Sectors
open scoped Classical

variable {S : Finset ℝ} {a b t s w : ℝ} {W P : Finset ℂ} {x y : ℂ}

def last (S : Finset ℝ) (b : ℝ) := (S.filter (· ≤ b)).card

theorem lower_iff (ht : t ∈ S) (a : ℝ) :
    Grid.rank S a ≤ Grid.rank S t ↔ a ≤ t := by
  exact ⟨fun h => le_of_not_gt (fun h' => h.not_gt (Grid.rank_strict ht h')),
    Grid.rank_mono S⟩

theorem upper_iff (ht : t ∈ S) (b : ℝ) :
    Grid.rank S t < last S b ↔ t ≤ b := by
  constructor
  · intro h
    by_contra! hc
    apply h.not_ge
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,he.trans_lt hc⟩
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,he.le.trans h⟩
    · intro hc
      exact (lt_irrefl t) ((Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨ht,h⟩))).2)

def closedLabels (P : Finset ℂ) (s w : ℝ) :=
  (slopeSet P).filter fun t => t ∈ Set.Icc (s-w) (s+w)

theorem lower_subset (S : Finset ℝ) (ha : a ≤ b) :
    S.filter (· < a) ⊆ S.filter (· ≤ b) := by
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,he.le.trans ha⟩

theorem closed_size (hw : W ⊆ P) (s : ℝ) (hw' : 0 < w) :
    last (slopeSet W) (s+w) - Grid.rank (slopeSet W) (s-w) ≤ (closedLabels P s w).card := by
  have hi : slopeSet W ⊆ slopeSet P := Finset.image_mono _ (codes_mono hw)
  rw [last,Grid.rank,← Finset.card_sdiff_of_subset
    (lower_subset (slopeSet W) (show s-w ≤ s+w by linarith))]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hi ht,le_of_not_gt
    (fun h => hb (Finset.mem_filter.mpr ⟨ht,h⟩)),he⟩

theorem meeting_closed (hx : x ∈ W) (hy : y ∈ W) (hxy : x.re < y.re) (s w : ℝ) :
    meeting W (Grid.rank (slopeSet W) (s-w)) (last (slopeSet W) (s+w)) x y ↔
      slope x y ∈ Set.Icc (s-w) (s+w) := by
  have ht := slope_mem hx hy hxy
  rw [meeting,tick,lower_iff ht,upper_iff ht]
  exact and_iff_right hxy

end SampleScreen

end Trace
end Directions
