module

public import Directions.Reduction.Trace27CloudScreen

/-!
# Open wedges preserve the one-point direction bound through weak limits
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap Wiring
open scoped Topology Classical

variable {P : Finset ℂ} {p q o : ℂ} {U V : Set (ℝ × ℝ)} {s w : ℝ}

def wedge (s w : ℝ) :=
  {z : Chord.Pair | |intercept s z.1 - intercept s z.2| < w*|z.1.1-z.2.1|}

theorem wedge_open (s w : ℝ) : IsOpen (wedge s w) := by
  unfold wedge intercept
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem wedge_ne {p q : ℝ × ℝ} (h : (p,q) ∈ wedge s w) : p.1 ≠ q.1 := by
  change |intercept s p - intercept s q| < w*|p.1-q.1| at h
  intro he
  rw [he,sub_self,abs_zero,mul_zero] at h
  exact (abs_nonneg _).not_gt h

theorem wedge_slope (h : (axis o p,axis o q) ∈ wedge s w) :
    p ≠ q ∧ slope p q ∈ Icc (s-w) (s+w) := by
  have he : p.re ≠ q.re := by
    intro he
    exact wedge_ne h (by simp only [axis,he])
  have hi : (axis o p,axis o q) ∈ stripDirections s w := by
    change |intercept s (axis o p) - intercept s (axis o q)| <
      w * |(axis o p).1-(axis o q).1| at h
    exact h.le
  refine ⟨ne_of_apply_ne _ he,?_⟩
  rcases lt_or_gt_of_ne he with h₁|h₁
  · exact (strip_iff h₁ _ _ _).mp hi
  · rw [slope_symm]
    apply (strip_iff h₁ o _ _).mp
    change |intercept s (axis o q) - intercept s (axis o p)| ≤
      w * |(axis o q).1-(axis o p).1|
    rw [abs_sub_comm,abs_sub_comm (axis o q).1]
    exact hi

theorem wedge_count (hp : Regular P) (hs : (picked P o U).Nonempty)
    (ht : U ×ˢ V ⊆ wedge s w) : (picked P o V).card ≤ (closedLabels P s w).card := by
  obtain ⟨p,hp'⟩ := hs
  obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hp'
  have hq (q : ℂ) (hq : q ∈ picked P o V) :
      q ∈ P.erase p ∧ slope p q ∈ Icc (s-w) (s+w) := by
    obtain ⟨hq,h₂⟩ := Finset.mem_filter.mp hq
    obtain ⟨he,hi⟩ := wedge_slope (p := p) (q := q) (o := o) (ht ⟨h₁,h₂⟩)
    exact ⟨Finset.mem_erase.mpr ⟨he.symm,hq⟩,hi⟩
  apply Finset.card_le_card_of_injOn (slope p)
  · intro q he
    obtain ⟨h₂,h₃⟩ := hq q he
    exact Finset.mem_filter.mpr ⟨Jet.seen_sub h₀ (Finset.mem_image_of_mem _ h₂),h₃⟩
  · intro q h₂ r h₃ h₄
    exact Jet.slope_injective hp h₀ (hq q h₂).1 (hq r h₃).1 h₄

theorem wedge_empirical (hp : Regular P) (hn : P.Nonempty)
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hs : 0 < (empiricalLaw o hn : Measure (ℝ × ℝ)).real U)
    (ht : U ×ˢ V ⊆ wedge s w) :
    (empiricalLaw o hn : Measure (ℝ × ℝ)).real V ≤
      fraction (closedLabels P s w).card P.card := by
  rw [empirical_mass o hn hu] at hs
  have he : (picked P o U).Nonempty := by
    by_contra hn'
    rw [Finset.not_nonempty_iff_eq_empty.mp hn',fraction,Finset.card_empty,
      Nat.cast_zero,zero_div] at hs
    exact lt_irrefl _ hs
  rw [empirical_mass o hn hv,fraction,fraction]
  exact div_le_div_of_nonneg_right (by exact_mod_cast wedge_count hp he ht) (Nat.cast_nonneg _)

end SampleScreen

end Trace
end Directions
