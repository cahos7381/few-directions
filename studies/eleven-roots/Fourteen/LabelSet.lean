/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountAction
public import Fourteen.Fragments

/-!
# Removing a set of labels in one of the five configurations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord
namespace Count

variable {w : ℂ} {i l : Fin 5} {S T : Finset ℕ} {X : Finset ℂ}
def marks (w : ℂ) (S : Finset ℕ) := S.image (fun n => w^n)
def piece (w : ℂ) (i : Fin 5) (S : Finset ℕ) := model w i \ marks w S

theorem pin_inj (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    Set.InjOn (fun n : ℕ => w^n) ↑(labels i) :=
  fun _ h _ h' => hw.pow_inj (labels_range i _ h) (labels_range i _ h')

theorem marks_card (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) :
    (marks w S).card = S.card :=
  card_image_of_injOn ((pin_inj hw i).mono (coe_subset.mpr hs))

theorem marks_sub (w : ℂ) (hs : S ⊆ labels i) : marks w S ⊆ model w i :=
  image_mono (fun n : ℕ => w^n) hs

theorem marks_eq (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (ht : T ⊆ labels i) :
    marks w S = marks w T ↔ S = T :=
  ⟨image_injOn_powerset_of_injOn (pin_inj hw i) (mem_powerset.mpr hs)
    (mem_powerset.mpr ht),congrArg _⟩

theorem piece_sub (w : ℂ) (i : Fin 5) (S : Finset ℕ) : piece w i S ⊆ model w i :=
  sdiff_subset

theorem piece_card (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) :
    (piece w i S).card = 14-S.card := by
  rw [piece,card_sdiff_of_subset (marks_sub w hs),marks_card hw hs,model_card hw]

theorem piece_exists (hw : IsPrimitiveRoot w 60) (hx : X ⊆ model w i) :
    ∃ S ⊆ labels i, S.card = 14-X.card ∧ X = piece w i S := by
  let S := (labels i).filter fun n => w^n ∉ X
  have hs : S ⊆ labels i := filter_subset ..
  have he : marks w S = model w i \ X := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
    intro hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,hz'⟩,rfl⟩
  exact ⟨S,hs,by rw [←marks_card hw hs,he,card_sdiff_of_subset hx,model_card hw],
    by rw [piece,he,Finset.sdiff_sdiff_eq_self hx]⟩

theorem index_eq (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (hc : S.card ≤ 4)
    (h : Projective (piece w i S) (piece w l T)) : i=l :=
  (projective_iff hw).mp (retained_extension (model_extremal hw i) (model_extremal hw l)
    (piece_sub ..) (piece_sub ..) (by rw [piece_card hw hs];omega) h)

theorem perm_sub (hs : S ⊆ labels i) (j : Fin 4) : S.image (perm i j) ⊆ labels i :=
  image_subset_iff.mpr (fun _ h => perm_mem i j _ (hs h))

theorem ordinary (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (ht : T ⊆ labels i)
    (hc : S.card ≤ 4) :
    Projective (piece w i S) (piece w i T) ↔ ∃ j, S.image (perm i j) = T := by
  have h₁ : 10 ≤ (piece w i S).card := by rw [piece_card hw hs];omega
  have h₂ (j) : (marks w S).image (move w i j) = marks w (S.image (perm i j)) := by
    rw [marks,marks,image_image,image_image]
    exact image_congr fun _ h => move_eq hw (hs h) j
  rw [piece,piece,omitted_equivalence (model_extremal hw i)
    (marks_sub w hs) (marks_sub w ht) h₁]
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨j,hj⟩ := (action_iff hw).mp hf
    have h₃ : (marks w S).image f = (marks w S).image (move w i j) :=
      image_congr fun _ h => hj _ (marks_sub w hs h)
    rw [h₃,h₂] at he
    exact ⟨j,(marks_eq hw (perm_sub hs j) ht).mp he⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,move_action hw i j,h₂ j⟩

end Count

end Fourteen
