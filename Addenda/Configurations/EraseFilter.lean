module

public import Addenda.Configurations.EraseEligible

/-!
# Removing the sets through a marked vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

theorem delete_count (h : ∀ X, X ∈ T ↔ X ∈ S ∧ t ∉ X) :
    T.card + (through S t).card = S.card := by
  have he : T = S.filter fun X => t ∉ X := by ext X;rw [h,mem_filter]
  rw [he,add_comm]
  exact card_filter_add_card_filter_not _

theorem marked (hd : (↑S : Set (Finset ℂ)).PairwiseDisjoint id) (t : ℂ) :
    (through S t).card = if t ∈ S.biUnion id then 1 else 0 := by
  split
  next h =>
    obtain ⟨X,hx,ht⟩ := mem_biUnion.mp h
    apply card_eq_one.mpr
    refine ⟨X,?_⟩
    ext Y
    rw [through_mem,mem_singleton]
    constructor
    · rintro ⟨hy,he⟩
      by_contra hh
      exact disjoint_left.mp (hd hy hx hh) he ht
    rintro rfl
    exact ⟨hx,ht⟩
  next h =>
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun X hx ht => h (mem_biUnion.mpr ⟨X,hx,ht⟩))

theorem without : X ⊆ A.erase t ↔ X ⊆ A ∧ t ∉ X := by
  refine ⟨fun h => ⟨h.trans (erase_subset ..),fun e => notMem_erase _ _ (h e)⟩,?_⟩
  exact fun h _ hx => mem_erase.mpr ⟨fun e => h.2 (e ▸ hx),h.1 hx⟩

theorem drop_diam (A : Finset ℂ) (t : ℂ) :
    (diameters (A.erase t)).card + (through (diameters A) t).card = (diameters A).card := by
  apply delete_count
  intro X
  constructor
  · intro h
    obtain ⟨x,hx,hy,rfl⟩ := mem_diam.mp h
    exact ⟨mem_diam.mpr ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hy).2,rfl⟩,
      (without.mp (diam_sub h)).2⟩
  rintro ⟨h,hne⟩
  have hs := without.mpr ⟨diam_sub h,hne⟩
  obtain ⟨x,hx,hy,rfl⟩ := mem_diam.mp h
  exact mem_diam.mpr ⟨x,hs (by simp),hs (by simp),rfl⟩

theorem drop_edge (A : Finset ℂ) (p t : ℂ) :
    (edges (A.erase t) p).card + (through (edges A p) t).card = (edges A p).card := by
  apply delete_count
  intro X
  rw [mem_edges,mem_edges,without]
  tauto

theorem drop_both (A : Finset ℂ) (p t : ℂ) :
    (overlap (A.erase t) p).card + (through (overlap A p) t).card = (overlap A p).card := by
  apply delete_count
  intro X
  simp only [overlap,mem_inter,mem_paired,balanced,mem_filter,mem_powersetCard,without]
  tauto

theorem drop_rem (A : Finset ℂ) (u t : ℂ) :
    (remainder (A.erase t) u).card + (through (remainder A u) t).card = (remainder A u).card := by
  apply delete_count
  intro X
  rw [mem_rem,mem_rem,without]
  tauto

end Deletion
end Triple

end Trace

end Directions
