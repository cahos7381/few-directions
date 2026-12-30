/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuPuncture

/-!
# Extending projectivities across a deletion
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- The graph of a projective bijection on the indicated sets. -/
structure Carries (F : Form) (A B : Finset ℂ) : Prop where
  proper : F.Proper
  count : A.card = B.card
  into : ∀ x ∈ A, ∃ y ∈ B, F.Holds x y

theorem projective_carrier : Projective A B ↔ ∃ F, Carries F A B :=
  ⟨fun ⟨he,F,hf,h⟩ => ⟨F,hf,he,h⟩, fun ⟨F,hf,hc,h⟩ => ⟨hc,F,hf,h⟩⟩

theorem Carries.eval_mem (a : Carries F A B) (hu : u ∈ A) :
    value F u ∈ B ∧ F.Holds u (value F u) := by
  obtain ⟨v,hv,he⟩ := a.into _ hu
  rw [value_eq a.proper he]
  exact ⟨hv,he⟩

theorem Carries.reverse (a : Carries F A B) : Carries (swap F) B A := by
  have hi : Set.InjOn (value F) ↑A := by
    intro x hx y hy he
    apply a.proper.inject (a.eval_mem hx).2
    rw [he]
    exact (a.eval_mem hy).2
  have hh : A.image (value F) = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ h => (a.eval_mem h).1)) (by rw [card_image_of_injOn hi,a.count])
  refine ⟨swap_proper a.proper,a.count.symm,?_⟩
  intro y hy
  rw [← hh] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨x,hx,swap_iff.mpr (a.eval_mem hx).2⟩

theorem Projective.symm (a : Projective A B) : Projective B A := by
  obtain ⟨_,h⟩ := projective_carrier.mp a
  exact projective_carrier.mpr ⟨_,h.reverse⟩

theorem Projective.trans (a : Projective A B) (b : Projective B C) : Projective A C := by
  obtain ⟨ha,F,hf,fa⟩ := a
  obtain ⟨hb,G,hg,gb⟩ := b
  refine ⟨ha.trans hb,compose G F,compose_proper hf hg,?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := fa _ hx
  obtain ⟨z,hz,h'⟩ := gb _ hy
  exact ⟨_,hz,compose_holds h h'⟩

theorem Projective.refl (A : Finset ℂ) : Projective A A :=
  Rotated.projective ⟨1,one_ne_zero,by simp⟩

theorem Carries.drop (a : Carries F A B) (hu : u ∈ A) (hv : v ∈ B)
    (he : F.Holds u v) : Carries F (A.erase u) (B.erase v) := by
  refine ⟨a.proper,by rw [card_erase_of_mem hu,card_erase_of_mem hv,a.count],?_⟩
  intro x hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  obtain ⟨y,hy,h⟩ := a.into x hx
  exact ⟨y,mem_erase.mpr ⟨fun e => hn (a.proper.inject h (e.symm ▸ he)),hy⟩,h⟩

theorem Carries.missing (a : Carries F (A.erase u) (B.erase v)) (b : Carries F A B)
    (hu : u ∈ A) : F.Holds u v := by
  obtain ⟨y,hy,he⟩ := b.into _ hu
  by_cases h : y = v
  · rwa [← h]
  obtain ⟨x,hx,hg⟩ := a.reverse.into y (mem_erase.mpr ⟨h,hy⟩)
  exact ((mem_erase.mp hx).1 (b.proper.inject (swap_iff.mp hg) he)).elim

theorem Extremal.torsion_mem (ha : Extremal A) (hu : u ∈ A) :
    ∃ k : ℕ, 0 < k ∧ u^k = 1 := by
  obtain ⟨_,F,_,_,he⟩ := ha
  exact (show u ∈ torsion F from he.symm ▸ hu).1

theorem Carries.torsion_set (ha : Extremal A) (hb : Extremal B)
    (hu : u ∈ A) (hc : Carries F (A.erase u) (B.erase v)) (hm : F.Mixed) :
    torsion F = (A : Set ℂ) := by
  apply ha.carries hc.proper hm (by rw [card_erase_of_mem hu,ha.1]) (erase_subset u A)
  intro x hx
  obtain ⟨y,hy,he⟩ := hc.into x hx
  exact ⟨ha.torsion_mem (mem_erase.mp hx).2,y,hb.torsion_mem (mem_erase.mp hy).2,he⟩

theorem Carries.lift_mixed (ha : Extremal A) (hb : Extremal B)
    (hu : u ∈ A) (hv : v ∈ B) (hc : Carries F (A.erase u) (B.erase v)) (hm : F.Mixed) :
    Carries F A B := by
  have he := torsion_set ha hb hu hc hm
  have ht := torsion_set hb ha hv hc.reverse (swap_mixed hm)
  refine ⟨hc.proper,ha.1.trans hb.1.symm,?_⟩
  intro x hx
  obtain ⟨h₁,y,h₂,h⟩ := (show x ∈ torsion F from he.symm ▸ hx)
  exact ⟨y,show y ∈ (B : Set ℂ) by rw [← ht]; exact ⟨h₂,x,h₁,swap_iff.mpr h⟩,h⟩

end Directions.BandGap.Lift.Fu
