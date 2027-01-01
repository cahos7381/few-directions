/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoNormal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

theorem apex_of_line (hp : ¬Collinear ℝ (P : Set ℂ))
    (hl : L⊆P) (hc : Collinear ℝ (L : Set ℂ)) (hn : 2≤L.card)
    (ht : P.card≤L.card+1) :
    ∃ F : PlaneMap, ∃ A, 2≤A.card ∧ P.image F=apex A := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  obtain ⟨F,_,_,hI,hF⟩ := Boundary.normalized_frame hp hxy
  let A := Boundary.base (P.image F)
  have hs : L ⊆ Boundary.sectionLine P x y :=
    fun _ hz => Boundary.mem_section.mpr ⟨hl hz,Boundary.collinear_zero hc hx hy hz⟩
  have hu : L.card≤A.card :=
    (card_le_card hs).trans_eq (Boundary.frame_count F hF).1.symm
  refine ⟨F,A,hn.trans hu,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · apply insert_subset hI
    intro p hp
    obtain ⟨hp,he⟩ := mem_layer.mp hp
    have hh := Boundary.mem_base.mp hp
    rwa [show (p.re:ℂ)=p by apply Complex.ext <;> simp [he]] at hh
  rw [card_apex,card_image_of_injective _ F.injective]
  omega

theorem apex_of_narrow (hp : ¬Collinear ℝ (P : Set ℂ)) (hw : ¬ Wide P) :
    ∃ F : PlaneMap, ∃ A, 2≤A.card ∧ P.image F=apex A := by
  unfold Wide at hw
  push Not at hw
  obtain ⟨L,hL,hc,hu⟩ := hw
  have hn : 2<P.card := by
    by_contra! h
    apply hp
    rcases h.eq_or_lt with h|h
    · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
      rw [coe_insert,coe_singleton]
      exact collinear_pair ..
    rcases P.eq_empty_or_nonempty with rfl|hP
    · rw [coe_empty];exact collinear_empty ..
    obtain ⟨p,rfl⟩ := card_eq_one.mp (show P.card=1 by have := card_pos.mpr hP;omega)
    rw [coe_singleton]
    exact collinear_singleton ..
  exact apex_of_line hp hL hc (by omega) (by omega)

theorem chart_of_wide (hp : ¬Collinear ℝ (P : Set ℂ)) (hw : Wide P) (hs : Supported P) :
    ∃ F : PlaneMap, (∀ z∈P.image F,z.im=0 ∨ z.im=1) ∨ Boundary.Axial (P.image F) := by
  obtain ⟨L,M,he,hL,hM⟩ := hs
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hw.left he hM)
  obtain ⟨F,_,_,hI,hF⟩ := Boundary.normalized_frame hp hxy
  have hu : Boundary.off (P.image F)⊆M.image F := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [←he] at hp
    exact mem_image_of_mem _ ((mem_union.mp hp).resolve_left (fun h => hn ((hF _).mpr
      (Boundary.collinear_zero hL hx hy h))))
  have hc := (col_image hM F).subset (show (↑(Boundary.off (P.image F)) : Set ℂ)⊆↑(M.image F)
    from hu)
  by_cases h : ∀ z∈P.image F,z.im=0 ∨ z.im=1
  · exact ⟨F,Or.inl h⟩
  push Not at h
  obtain ⟨z,hz,h₁,h₂⟩ := h
  let t := z.re/(1-z.im)
  let G := changeAxes 1 t 0 1 (-t) 0 (by norm_num)
  refine ⟨F.trans G,Or.inr ?_⟩
  intro p hp
  change p∈P.image (G ∘ F) at hp
  rw [←image_image] at hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  by_cases h₀ : w.im=0
  · exact Or.inl (by simp [G,h₀])
  right
  have ht := Boundary.collinear_zero hc (mem_filter.mpr ⟨hI,one_ne_zero⟩)
    (mem_filter.mpr ⟨hz,h₁⟩) (mem_filter.mpr ⟨hw,h₀⟩)
  simp only [det,sub_re,sub_im,I_re,I_im,sub_zero] at ht
  have hh : 1-z.im≠0 := sub_ne_zero.mpr (Ne.symm h₂)
  simp [G,t]
  field_simp
  linarith

def Model (P : Finset ℂ) : Prop :=
  (∃ A, 2≤A.card ∧ P=apex A) ∨ (∃ A B, 2≤A.card ∧ 2≤B.card ∧ P=strips A B) ∨
  (∃ A B Z, Proper A B ∧ Z⊆{(0:ℂ)} ∧ P=axes A B Z)

theorem models (hp : ¬Collinear ℝ (P : Set ℂ)) (hs : Supported P) :
    ∃ F : PlaneMap, Model (P.image F) := by
  by_cases hw : Wide P
  · obtain ⟨F,h⟩ := chart_of_wide hp hw hs
    exact ⟨F,Or.inr (h.imp (wide_strips (hw.image F)) (wide_axes (hw.image F)))⟩
  obtain ⟨F,h⟩ := apex_of_narrow hp hw
  exact ⟨F,Or.inl h⟩


end TwoLine


end Directions.Critical
