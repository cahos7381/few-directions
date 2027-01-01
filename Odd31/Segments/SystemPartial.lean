/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Partial systems, sharp size bounds and affine transport. -/

namespace System

/-- A set of primitive segments with distinct directions and pairwise contact.
Unlike a complete system it need not cover all directions. -/
structure Partial (P : Finset ℂ) (S : Finset Edge) : Prop where
  primitive : ∀ e ∈ S, Primitive P e
  compatible : ∀ e ∈ S, ∀ f ∈ S, Compatible e f
  injective : Set.InjOn color (S : Set Edge)

def HasSize (P : Finset ℂ) (n : ℕ) := ∃ S, Partial P S ∧ S.card = n

def Optimal (P : Finset ℂ) (n : ℕ) := HasSize P n ∧ ∀ m, HasSize P m → m ≤ n

variable {P Q : Finset ℂ} {S U : Finset Edge} {m n : ℕ}

theorem Valid.toPartial (h : Valid P S) : Partial P S :=
  ⟨h.primitive,h.compatible,h.injective⟩

theorem Partial.subset (h : Partial P S) (hs : U ⊆ S) : Partial P U :=
  ⟨fun _ he => h.primitive _ (hs he),
   fun _ he _ hf => h.compatible _ (hs he) _ (hs hf),
   fun _ he _ hf hh => h.injective (hs he) (hs hf) hh⟩

theorem Partial.colors (h : Partial P S) : S.image color ⊆ codes P := by
  intro c hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  exact (h.primitive _ he).mem

theorem Partial.bound (h : Partial P S) : S.card ≤ (lines P).card := by
  rw [card_lines,←card_image_of_injOn h.injective]
  exact card_le_card h.colors

theorem Partial.full (h : Partial P S) (hc : (lines P).card ≤ S.card) : Valid P S := by
  have hh : S.image color = codes P := by
    apply eq_of_subset_of_card_le h.colors
    rwa [card_image_of_injOn h.injective,←card_lines]
  exact ⟨h.primitive,h.compatible,h.injective,fun c hm => mem_image.mp (hh.symm ▸ hm)⟩

theorem Partial.image (h : Partial P S) (F : PlaneMap) :
    Partial (P.image F) (S.image (transport F)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (h.primitive _ ha).image F
  · intro e he f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    rcases h.compatible _ ha _ hb with t|t
    · exact Or.inl (t.image F (h.primitive _ ha).2.2.1)
    exact Or.inr (t.image F (h.primitive _ hb).2.2.1)
  · intro e he f hf hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    apply congrArg (transport F)
    exact h.injective ha hb ((color_iff F (h.primitive _ ha).2.2.1
      (h.primitive _ hb).2.2.1).mp hh)

theorem HasSize.image (h : HasSize P n) (F : PlaneMap) : HasSize (P.image F) n := by
  obtain ⟨S,hs,rfl⟩ := h
  refine ⟨_,hs.image F,card_image_of_injective _ ?_⟩
  intro e f he
  exact Prod.ext (F.injective (congrArg Prod.fst he)) (F.injective (congrArg Prod.snd he))

theorem hasSize_image_iff (F : PlaneMap) : HasSize (P.image F) n ↔ HasSize P n := by
  refine ⟨fun h => ?_,fun h => h.image F⟩
  have hh := h.image F.symm
  rwa [image_image,show (F.symm ∘ F)=id from funext F.symm_apply_apply,image_id] at hh

theorem optimal_image_iff (F : PlaneMap) : Optimal (P.image F) n ↔ Optimal P n := by
  simp only [Optimal,hasSize_image_iff]

theorem HasSize.mono (h : HasSize P n) (hm : m ≤ n) : HasSize P m := by
  obtain ⟨S,hs,rfl⟩ := h
  obtain ⟨U,hu,hh⟩ := exists_subset_card_eq hm
  exact ⟨_,hs.subset hu,hh⟩

theorem HasSize.bound (h : HasSize P n) : n ≤ (lines P).card := by
  obtain ⟨S,hs,rfl⟩ := h
  exact hs.bound

theorem HasSize.full (h : HasSize P n) (he : (lines P).card ≤ n) : HasCompleteSystem P := by
  obtain ⟨S,hs,rfl⟩ := h
  exact ⟨_,hs.full he⟩

theorem Optimal.unique (h : Optimal P m) (h' : Optimal P n) : m = n :=
  Nat.le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem Optimal.spectrum (h : Optimal P n) : HasSize P m ↔ m ≤ n :=
  ⟨h.2 _,h.1.mono⟩

theorem optimal_full (h : HasCompleteSystem P) : Optimal P (lines P).card := by
  obtain ⟨S,hs⟩ := h
  exact ⟨⟨S,hs.toPartial,hs.card⟩,fun _ hm => hm.bound⟩

theorem optimal_one_short (h : ¬ HasCompleteSystem P) (hs : HasSize P ((lines P).card-1)) :
    Optimal P ((lines P).card-1) := by
  refine ⟨hs,fun m hm => ?_⟩
  have hn : ¬ (lines P).card ≤ m := fun he => h (hm.full he)
  omega

end System


end Directions.Critical
