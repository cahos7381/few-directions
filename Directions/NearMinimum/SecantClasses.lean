module

public import Directions.NearMinimum.SecantIso

/-!
# Two numbers determine an endpoint choice up to reflection

The diameter, if present, is fixed. The other two secants are
interchanged. Every pair of feasible counts of deleted near ends
therefore gives exactly one class.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Chord Twin

variable {h r i j : ℕ} {U V A B D E : Finset ℂ} {p : ℂ}

theorem marks_split (hd : D ⊆ heads h p) :
    D = D ∩ axial h p ∪ D ∩ lateral h p := by
  rw [← inter_union_distrib_left,←parts,inter_eq_left.mpr hd]

theorem marks_size (hd : D ⊆ heads h p) :
    D.card = (D ∩ axial h p).card + (D ∩ lateral h p).card := by
  conv => lhs; rw [marks_split hd]
  rw [card_union_of_disjoint ((separate h p).mono inter_subset_right inter_subset_right)]

theorem choose_marks (hi : i ≤ (axial h p).card) (hj : j ≤ (lateral h p).card) :
    ∃ D ⊆ heads h p, (D ∩ axial h p).card = i ∧ (D ∩ lateral h p).card = j := by
  obtain ⟨U,hU,rfl⟩ := exists_subset_card_eq hi
  obtain ⟨V,hV,rfl⟩ := exists_subset_card_eq hj
  refine ⟨U ∪ V,by rw [parts];exact union_subset_union hU hV,?_,?_⟩
  · have he : (U ∪ V) ∩ axial h p = U := by
      ext x
      rw [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hv => disjoint_left.mp (separate _ p) h.2 (hV hv)),
        fun h => ⟨Or.inl h,hU h⟩⟩
    rw [he]
  have he : (U ∪ V) ∩ lateral h p = V := by
    ext x
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hu => disjoint_left.mp (separate _ _) (hU hu) h.2),
      fun h => ⟨Or.inr h,hV h⟩⟩
  rw [he]

theorem singleton_subsets (h : A.card ≤ 1) (hu : U ⊆ A) (hv : V ⊆ A) (he : U.card = V.card) :
    U = V := by
  by_cases h0 : U.card = 0
  · rw [card_eq_zero.mp h0,card_eq_zero.mp (he.symm.trans h0)]
  exact (eq_of_subset_of_card_le hu (by omega)).trans (eq_of_subset_of_card_le hv (by omega)).symm

theorem lateral_subsets (a : Short h r) (hu : U ⊆ lateral h (pole h r))
    (hv : V ⊆ lateral h (pole h r)) (he : U.card = V.card) :
    U = V ∨ U.image (mirror (pole h r)) = V := by
  have hl := a.lateral_bound
  by_cases h0 : U.card = 0
  · left;rw [card_eq_zero.mp h0,card_eq_zero.mp (he.symm.trans h0)]
  by_cases h2 : 2 ≤ U.card
  · exact Or.inl ((eq_of_subset_of_card_le hu (by omega)).trans
      (eq_of_subset_of_card_le hv (by omega)).symm)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show V.card = 1 by omega)
  have h₁ := hu (show x ∈ U by simp [hx])
  have h₂ := hv (show y ∈ V by simp [hy])
  obtain ⟨h₃,h₄⟩ := a.external.lateral_pair a.axis_root h₁
  have hs := insert_subset h₃ (singleton_subset_iff.mpr h₁)
  have ht := eq_of_subset_of_card_le hs (by rwa [card_pair h₄])
  rw [←ht,mem_insert,mem_singleton] at h₂
  rw [hx,hy,image_singleton]
  rcases h₂ with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl rfl

theorem axis_image (e : External h p) (hu : U ⊆ axial h p) :
    U.image (mirror p) = U := by
  have h : U.image (mirror p) = U.image id := image_congr fun _ hx =>
    (e.axis_iff (mem_filter.mp (hu hx)).1).mp (hu hx)
  rwa [image_id] at h

theorem Form.count_iff (f : Form h r D) (g : Form h r E) :
    affineClass (figure h r D) = affineClass (figure h r E) ↔
      (D ∩ axial h (pole h r)).card = (E ∩ axial h (pole h r)).card ∧
      (D ∩ lateral h (pole h r)).card = (E ∩ lateral h (pole h r)).card := by
  let p := pole h r
  have e := f.external
  rw [f.equiv g]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    have ha : (axial h p).image (mirror p) = axial h p := axis_image e (Subset.refl _)
    have hl : (lateral h p).image (mirror p) = lateral h p :=
      mirror_set e.nz (fun _ hx => (e.lateral_pair f.axis_root hx).1)
    have eq (A : Finset ℂ) (hA : A.image (mirror p) = A) :
        (D ∩ A).card = (D.image (mirror p) ∩ A).card := by
      rw [←card_image_of_injective (D ∩ A) (mirror_map e.nz),image_inter _ _ (mirror_map e.nz),hA]
    exact ⟨eq _ ha,eq _ hl⟩
  rintro ⟨hi,hj⟩
  have hl : (axial h p).card ≤ 1 := by rw [f.axial_card];split <;> omega
  have hi' := singleton_subsets hl inter_subset_right inter_subset_right hi
  rcases lateral_subsets f.toShort inter_subset_right inter_subset_right hj with ht|ht
  · left
    exact (marks_split f.sub).trans (by rw [hi',ht,←marks_split g.sub])
  right
  calc
    D.image (mirror p) = ((D ∩ axial h p) ∪ (D ∩ lateral h p)).image (mirror p) :=
      congrArg _ (marks_split f.sub)
    _ = _ := by rw [image_union,axis_image e inter_subset_right,hi',ht,←marks_split g.sub]

end Solo

end Directions
