/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.FullGraph
public import Fourteen.Packing
public import Fourteen.SevenClasses

/-!
# Projectivities of retained vertices and omitted vertices
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord

variable {A B X Y : Finset ℂ} {F : Form} {f : ℂ → ℂ}

theorem Carries.image_eq (g : Carries F A B) : A.image (value F) = B :=
  eq_of_subset_of_card_le (g.image_mem Subset.rfl).1 (by rw [(g.image_mem Subset.rfl).2,g.count])

theorem Carries.injOn (g : Carries F A B) : Set.InjOn (value F) ↑A := by
  intro x hx y hy e
  exact g.proper.inject (g.eval_mem hx).2 (by rw [e];exact (g.eval_mem hy).2)

theorem Carries.restrict (g : Carries F A B) (hx : X ⊆ A) :
    Carries F X (X.image (value F)) := by
  refine ⟨g.proper,(g.image_mem hx).2.symm,?_⟩
  exact fun x h => ⟨_,mem_image_of_mem _ h,(g.eval_mem (hx h)).2⟩

theorem Carries.omitted (g : Carries F A B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (ht : Carries F (A \ X) (B \ Y)) : X.image (value F) = Y := by
  have he := ht.image_eq
  rw [image_sdiff_of_injOn g.injOn hx,g.image_eq] at he
  have he' := congrArg (fun C => B \ C) he
  rw [Finset.sdiff_sdiff_eq_self (g.image_mem hx).1,Finset.sdiff_sdiff_eq_self hy] at he'
  exact he'

theorem Action.image_eq (a : Action A f) : A.image f = A := by
  exact eq_of_subset_of_card_le (image_subset_iff.mpr a.closed)
    (by rw [card_image_of_injOn a.inj])

theorem Action.projective_image (a : Action A f) (hx : X ⊆ A) :
    Projective X (X.image f) := by
  obtain ⟨F,hp,he⟩ := a.graph
  exact ⟨(card_image_of_injOn (a.inj.mono (coe_subset.mpr hx))).symm,F,hp,
    fun x h => ⟨_,mem_image_of_mem _ h,he x (hx h)⟩⟩

theorem omitted_equivalence (ha : Extremal A) (hx : X ⊆ A) (hy : Y ⊆ A)
    (hc : 10 ≤ (A \ X).card) :
    Projective (A \ X) (A \ Y) ↔ ∃ f, Action A f ∧ X.image f = Y := by
  constructor
  · intro he
    obtain ⟨F,g⟩ := projective_carrier.mp he
    have hf := extend_ten ha.copy ha.copy g.proper (sdiff_subset : A \ X ⊆ A) hc (by
      intro x hx
      obtain ⟨y,hy,he⟩ := g.into x hx
      exact ⟨y,(mem_sdiff.mp hy).1,he⟩)
    exact ⟨value F,⟨fun _ hx => (hf.eval_mem hx).1,F,hf.proper,
      fun _ hx => (hf.eval_mem hx).2⟩,hf.omitted hx hy g⟩
  rintro ⟨f,hf,rfl⟩
  have ht := hf.projective_image (show A \ X ⊆ A from sdiff_subset)
  rwa [image_sdiff_of_injOn hf.inj hx,hf.image_eq] at ht

theorem retained_extension (ha : Extremal A) (hb : Extremal B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hc : 10 ≤ X.card) (he : Projective X Y) : Projective A B := by
  obtain ⟨F,g⟩ := projective_carrier.mp he
  exact projective_carrier.mpr ⟨F,extend_ten ha.copy hb.copy g.proper hx hc (by
    intro x h
    obtain ⟨y,h₁,h₂⟩ := g.into x h
    exact ⟨y,hy h₁,h₂⟩)⟩

end Fourteen
