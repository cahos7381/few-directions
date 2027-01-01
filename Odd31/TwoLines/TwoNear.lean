/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

/-- A direct test for one-point deletion symmetry. -/
def missing (P : Finset ℂ) (o : ℂ) := P.image (fun p => o+o-p) \ P

theorem missing_le_one_iff : (missing P o).card≤1 ↔
    SymmetricAt P o ∨ ∃ p∈P, SymmetricAt (P.erase p) o := by
  constructor
  · intro h
    by_cases hc : SymmetricAt P o
    · exact Or.inl hc
    right
    unfold SymmetricAt at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    have hu : o+o-p∈missing P o := mem_sdiff.mpr ⟨mem_image_of_mem _ hp,hn⟩
    refine ⟨p,hp,?_⟩
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro he
      apply hn
      rwa [← he,sub_sub_cancel]
    by_contra hn'
    have hv : o+o-q∈missing P o := mem_sdiff.mpr ⟨mem_image_of_mem _ hq,hn'⟩
    exact hne (sub_right_inj.mp (card_le_one.mp h _ hv _ hu))
  rintro (h|⟨p,hp,h⟩)
  · have he : missing P o=∅ := sdiff_eq_empty_iff_subset.mpr (image_subset_iff.mpr h)
    simp [he]
  have hs : missing P o ⊆ {o+o-p} := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    by_cases he : q=p
    · rw [he];exact mem_singleton_self _
    exact (hn (mem_erase.mp (h _ (mem_erase.mpr ⟨he,hq⟩))).2).elim
  exact (card_le_card hs).trans_eq (card_singleton _)

theorem near_iff : NearCentre P ↔ ∃ o, (missing P o).card≤1 := by
  simp only [missing_le_one_iff]
  constructor
  · rintro (⟨o,h⟩|⟨p,hp,o,h⟩)
    · exact ⟨o,Or.inl h⟩
    exact ⟨o,Or.inr ⟨p,hp,h⟩⟩
  rintro ⟨o,h|⟨p,hp,h⟩⟩
  · exact Or.inl ⟨o,h⟩
  exact Or.inr ⟨p,hp,o,h⟩

theorem axes_near (hz : Z⊆{(0:ℂ)}) (hg : gap A+gap B≤1) :
    NearCentre (axes A B Z) := by
  have hs : missing (axes A B Z) 0 ⊆ layer 0 (reflect A\A) ∪ post (reflect B\B) := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [add_zero,zero_sub] at hn ⊢
    rcases cases_axes hz hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|rfl
    · have hi : (-p).im=0 := by simp [h₂]
      refine mem_union_left _ (mem_layer.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,hi⟩)
      · exact reflect_neg (sub_reflect _ h₁)
      exact fun he => hn (sub_h (mem_layer.mpr ⟨he,hi⟩))
    · have hi : (-p).re=0 := by simp [h₂]
      refine mem_union_right _ (mem_post.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,hi⟩)
      · exact reflect_neg (sub_reflect _ h₁)
      exact fun he => hn (sub_v (mem_post.mpr ⟨he,hi⟩))
    exact (hn (by rwa [neg_zero])).elim
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_layer,card_post] at ht
  exact near_iff.mpr ⟨0,ht.trans hg⟩


end TwoLine


end Directions.Critical
