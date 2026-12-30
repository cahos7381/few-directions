module

public import Lift30.Background.Structure.SkipTriangle

/-!
# Deleting one hidden vertex and one exposed vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Apex Chord Trim Moving

variable {n j : ℕ} {q z : ℂ}

def polygon (n j : ℕ) := roots n \ {left n j,-right n j}
def figure (n j : ℕ) (q : ℂ) := Trim.figure (polygon n j) q

theorem mem_polygon :
    z ∈ polygon n j ↔ z ∈ roots n ∧ z ≠ left n j ∧ z ≠ -right n j := by
  simp [polygon]

namespace Window

theorem link (a : Window n j) : (left n j)^2 ≠ (right n j)^2 :=
  Cot.different_sq (by have := a.size;omega) (edge_root a.pos) _

theorem distinct (a : Window n j) : left n j ≠ right n j :=
  fun h => a.link (congrArg (· ^ 2) h)

theorem separate (a : Window n j) : left n j ≠ -right n j :=
  fun h => a.link (by rw [h,neg_sq])

theorem full (a : Window n j) : both (polygon n j) = roots n := by
  apply Subset.antisymm (double a.pos a.even (show polygon n j ⊆ roots n from sdiff_subset))
  intro z hz
  rw [mem_both,mem_polygon,mem_polygon]
  have h := neg_root a.pos a.even hz
  have hn := unit_ne (roots_unit a.pos hz)
  by_cases he : z = left n j
  · exact Or.inr ⟨h,fun e => hn (neg_eq_self.mp (e.trans he.symm)),
      fun e => a.distinct (he.symm.trans (neg_inj.mp e))⟩
  by_cases hf : z = -right n j
  · exact Or.inr ⟨h,fun e => a.distinct (e.symm.trans (neg_eq_iff_eq_neg.mpr hf)),
      fun e => hn (neg_eq_self.mp (e.trans hf.symm))⟩
  exact Or.inl ⟨hz,he,hf⟩

theorem count (a : Window n j) : (polygon n j).card+2 = n := by
  have ht : ({left n j,-right n j} : Finset ℂ) ⊆ roots n :=
    insert_subset a.hL (singleton_subset_iff.mpr (neg_root a.pos a.even a.hR))
  have h := card_sdiff_add_card_eq_card ht
  rwa [card_pair a.separate,card_roots a.pos] at h

theorem layer (a : Window n j) : OneLayer (polygon n j) n :=
  OneLayer.of_dense a.pos sdiff_subset (by have := a.count;have := a.size;omega)

theorem left_cap (a : Window n j) : left n j ∈ cap (roots n) (tip n j) :=
  (a.short.exponent_arc (by have := a.stop;omega : j < n)).mpr ⟨a.start,by omega⟩

theorem right_up (a : Window n j) : 0 < (right n j).im :=
  to_top (show Twin.Short n (j+2) from ⟨by omega,by have := a.stop;omega⟩)

theorem right_clear (a : Window n j) : -right n j ∉ arcs n (tip n j) := by
  rw [arcs,symmetric,mem_both]
  rintro (h|h)
  · have := (a.short.exponent_arc (by have := a.stop;omega : j+2 < n)).mp h
    omega
  change -right n j ∈ Twin.arc n (Twin.pole n (j+1)) at h
  rw [a.short.arc_eq] at h
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  obtain ⟨hk,hl⟩ := mem_Ioo.mp hk
  have hu := to_top (show Twin.Short n k from ⟨hk,by have := a.stop;omega⟩)
  rw [e,neg_im] at hu
  linarith [a.right_up]

theorem ends_out (a : Window n j) : -right n j ∉ ends 1 (centre n j) := by
  have hne : right n j ≠ centre n j := fun e =>
    (show j+2 ≠ j+1 by omega) ((edge_root a.pos).pow_inj (by have := a.stop;omega)
      (by have := a.stop;omega) e)
  have h := a.right_up
  have h' := a.above
  rw [ends,symmetric,mem_both,mem_insert,mem_insert,mem_singleton,mem_singleton]
  rintro ((e|e)|(e|e))
  · rw [e,one_im] at h;exact lt_irrefl _ h
  · exact hne e
  · have := congrArg Complex.im e
    rw [neg_im,one_im] at this
    linarith
  have := congrArg Complex.im e
  rw [neg_im] at this
  linarith

theorem kept (a : Window n j) : ends 1 (centre n j) ⊆ polygon n j := by
  have hr := double a.pos a.even
    (insert_subset (one_mem_roots a.pos) (singleton_subset_iff.mpr a.hC))
  have hd := ends_disjoint a.pos a.even (one_mem_roots a.pos) a.hC
    a.short.first a.short.last
  intro z hz
  refine mem_polygon.mpr ⟨hr hz,?_,fun e => a.ends_out (e ▸ hz)⟩
  rintro rfl
  exact disjoint_left.mp hd hz (mem_both.mpr (Or.inl a.left_cap))

theorem retained (a : Window n j) : Retained n (tip n j) (polygon n j) (2*j-1) := by
  have ht : (1:ℂ) ∈ ends 1 (centre n j) := mem_both.mpr (Or.inl (by simp))
  have hu : centre n j ∈ ends 1 (centre n j) := mem_both.mpr (Or.inl (by simp))
  refine ⟨sdiff_subset,?_,1,a.kept ht,_,a.kept hu,a.short.different,a.short.first,a.short.last,
    a.kept ((symmetric ..).mpr ht),a.kept ((symmetric ..).mpr hu)⟩
  have hsub : arcs n (tip n j) ⊆ roots n := double a.pos a.even (filter_subset ..)
  have he : polygon n j ∩ arcs n (tip n j) = (arcs n (tip n j)).erase (left n j) := by
    ext z
    have hm : z ∈ arcs n (tip n j) → z ∈ roots n := fun h => hsub h
    have hn : z ∈ arcs n (tip n j) → z ≠ -right n j := fun h e => a.right_clear (e ▸ h)
    rw [mem_inter,mem_polygon,mem_erase]
    tauto
  have hl : left n j ∈ arcs n (tip n j) := mem_both.mpr (Or.inl a.left_cap)
  rw [he,card_erase_of_mem hl]
  exact congrArg (· - 1) (arcs_size
    (regular_focus (by have := a.stop;omega : 2*j+3 ≤ n)) a.pos a.even)

end Window

end Skip

end Directions
