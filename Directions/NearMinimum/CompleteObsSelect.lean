module

public import Directions.NearMinimum.CompleteObsInverse
public import Directions.NearMinimum.LinearModel

/-!
# Selecting an arbitrary even number of rotation parameters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}

abbrev poly := Directions.roots

theorem select_signs (hh : 0<h) (he : Even h) (hr : r+2*B.card ≤ h) (hs : Even r) :
    ∃ S ⊆ poly h, SymmetricAtZero S ∧ S.card = r ∧ Disjoint S B := by
  let V := B ∪ B.image (-·)
  let L := poly h \ V
  have hv : V.card ≤ B.card+B.card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have hl : r ≤ L.card := by
    have ht := card_sdiff_add_card_inter (poly h) V
    rw [show (poly h).card=h from card_roots hh] at ht
    have hi : (poly h ∩ V).card ≤ V.card := card_le_card inter_subset_right
    unfold L
    omega
  obtain ⟨l,rfl⟩ := hs
  have h₁ := pairs_card L
  obtain ⟨A,ha',hi,hc⟩ := representatives L (show l ≤ _ by omega)
  have ha : A ⊆ poly h := ha'.trans sdiff_subset
  have hu (x : ℂ) (hx : x ∈ A) : -x ∈ poly h := by
    rw [poly,mem_roots hh,he.neg_pow]
    exact (mem_roots hh).mp (ha hx)
  refine ⟨A ∪ A.image (-·),union_subset ha (image_subset_iff.mpr hu),?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (by simpa using hu)
  · have hd : Disjoint A (A.image (-·)) := by
      apply disjoint_left.mpr
      intro x hx ht'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht'
      have ht : -y=y := hi hx hy (neg_sq ..)
      exact unit_ne (roots_unit hh (ha hy)) (neg_eq_self.mp ht)
    rw [card_union_of_disjoint hd,card_image_of_injective _ neg_injective,hc]
  apply disjoint_left.mpr
  intro x hx hx'
  rcases mem_union.mp hx with h|h
  · exact (mem_sdiff.mp (ha' h)).2 (mem_union_left _ hx')
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact (mem_sdiff.mp (ha' hy)).2 (mem_union_right _ (mem_image.mpr ⟨_,hx',neg_neg y⟩))

theorem enumeration (S : Finset ℂ) :
    ∃ g : ℕ → ℂ, Set.InjOn g ↑(range S.card) ∧ (range S.card).image g=S := by
  let g (i : ℕ) := if hi : i<S.card then (S.equivFin.symm ⟨i,hi⟩).val else 0
  have h (i) (hi : i ∈ range S.card) :
      g i = (S.equivFin.symm ⟨i,mem_range.mp hi⟩).val := dite_eq_left _
  have hu : Set.InjOn g ↑(range S.card) := by
    intro i hi j hj he
    rw [h i hi,h j hj] at he
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))
  refine ⟨g,hu,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    rw [h _ hi]
    exact Subtype.property _
  rw [card_image_of_injOn hu,card_range]

end RimRows

end Directions
