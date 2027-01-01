/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoIntersect

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def Supported (P : Finset ℂ) : Prop :=
  ∃ L M : Finset ℂ, L ∪ M=P ∧ Collinear ℝ (L : Set ℂ) ∧ Collinear ℝ (M : Set ℂ)

def Wide (P : Finset ℂ) : Prop :=
  ∀ L⊆P, Collinear ℝ (L : Set ℂ) → L.card+2 ≤ P.card

theorem flat (h : ∀ z∈L,z.im=t) : Collinear ℝ (L : Set ℂ) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨⟨0,t⟩,1,?_⟩
  intro z hz
  exact ⟨z.re,by apply Complex.ext <;> simp [h z hz]⟩

theorem vertical (h : ∀ z∈L,z.re=t) : Collinear ℝ (L : Set ℂ) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨⟨t,0⟩,I,?_⟩
  intro z hz
  exact ⟨z.im,by apply Complex.ext <;> simp [h z hz]⟩

theorem col_image (h : Collinear ℝ (L : Set ℂ)) (F : PlaneMap) :
    Collinear ℝ (↑(L.image F) : Set ℂ) := by
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨F p,F.linear v,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨r,hr⟩ := hv _ hw
  exact ⟨r,by rw [hr,F.map_vadd,map_smul]⟩

theorem Supported.image (h : Supported P) (F : PlaneMap) : Supported (P.image F) := by
  obtain ⟨L,M,rfl,hL,hM⟩ := h
  exact ⟨_,_,(image_union ..).symm,col_image hL F,col_image hM F⟩

theorem Wide.image (h : Wide P) (F : PlaneMap) : Wide (P.image F) := by
  intro L hL hC
  have hs := image_mono F.symm hL
  rw [image_affine_symm] at hs
  have hu := h _ hs (col_image hC _)
  rw [card_image_of_injective _ F.symm.injective] at hu
  rwa [card_image_of_injective _ F.injective]

theorem Wide.left (h : Wide P) (he : L∪M=P) (hM : Collinear ℝ (M : Set ℂ)) : 2≤L.card := by
  subst P
  have := h M (subset_union_right ..) hM
  have := card_union_le L M
  omega

theorem Wide.right (h : Wide P) (he : L∪M=P) (hL : Collinear ℝ (L : Set ℂ)) : 2≤M.card :=
  h.left ((union_comm ..).trans he) hL

theorem wide_strips (h : Wide P) (he : ∀ z∈P,z.im=0 ∨ z.im=1) :
    ∃ A B, 2≤A.card ∧ 2≤B.card ∧ P=strips A B := by
  let A := Boundary.base P
  let B := (Boundary.off P).image Complex.re
  have hu : strips A B=P := by
    ext z
    rw [strips,mem_union,mem_layer,mem_layer]
    constructor
    · rintro (⟨hz,hi⟩|⟨hz,hi⟩)
      · have ht := Boundary.mem_base.mp hz
        rwa [show (z.re:ℂ)=z by apply Complex.ext <;> simp [hi]] at ht
      obtain ⟨w,hw,hw'⟩ := mem_image.mp hz
      obtain ⟨hw,hh⟩ := mem_filter.mp hw
      have hv : w=z := Complex.ext hw' (((he _ hw).resolve_left hh).trans hi.symm)
      exact hv ▸ hw
    intro hz
    rcases he _ hz with hi|hi
    · exact Or.inl ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hz,hi⟩),hi⟩
    exact Or.inr ⟨mem_image_of_mem _ (show z∈Boundary.off P from mem_filter.mpr
      ⟨hz,by simp [hi]⟩),hi⟩
  have h₁ := h.left hu (flat (t:=1) (fun _ hp => (mem_layer.mp hp).2))
  have h₂ := h.right hu (flat (t:=0) (fun _ hp => (mem_layer.mp hp).2))
  exact ⟨A,B,by simpa using h₁,by simpa using h₂,hu.symm⟩

theorem wide_axes (h : Wide P) (he : Boundary.Axial P) :
    ∃ A B Z, Proper A B ∧ Z⊆{(0:ℂ)} ∧ P=axes A B Z := by
  let A := (P.image Complex.re).erase 0
  let B := (P.image Complex.im).erase 0
  let Z := P ∩ {0}
  have hz : Z ⊆ {(0:ℂ)} := inter_subset_right
  have hu : axes A B Z=P := by
    ext z
    rw [axes,mem_union,mem_union,mem_layer,mem_post]
    constructor
    · rintro ((⟨hz,hi⟩|⟨hz,hi⟩)|hh)
      · obtain ⟨hn,hz⟩ := mem_erase.mp hz
        obtain ⟨w,hw,hh⟩ := mem_image.mp hz
        have hv : w=z := Complex.ext hh (((he _ hw).resolve_right (hh ▸ hn)).trans hi.symm)
        exact hv ▸ hw
      · obtain ⟨hn,hz⟩ := mem_erase.mp hz
        obtain ⟨w,hw,hh⟩ := mem_image.mp hz
        have hv : w=z := Complex.ext (((he _ hw).resolve_left (hh ▸ hn)).trans hi.symm) hh
        exact hv ▸ hw
      exact (mem_inter.mp hh).1
    intro hz
    by_cases hr : z.re=0
    · by_cases hi : z.im=0
      · exact Or.inr (mem_inter.mpr ⟨hz,mem_singleton.mpr (Complex.ext hr hi)⟩)
      exact Or.inl (Or.inr ⟨mem_erase.mpr ⟨hi,mem_image_of_mem _ hz⟩,hr⟩)
    exact Or.inl (Or.inl ⟨mem_erase.mpr ⟨hr,mem_image_of_mem _ hz⟩,(he _ hz).resolve_right hr⟩)
  have h₁ := h.left (show layer 0 A ∪ (post B ∪ Z)=P by rw [← union_assoc];exact hu)
    (vertical (t:=0) (by
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact (mem_post.mp hp).2
      rw [mem_singleton.mp (hz hp)];rfl))
  have h₂ := h.left (show post B ∪ (layer 0 A ∪ Z)=P by
      rw [← union_assoc,union_comm (post B)];exact hu)
    (flat (t:=0) (by
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact (mem_layer.mp hp).2
      rw [mem_singleton.mp (hz hp)];rfl))
  exact ⟨A,B,Z,⟨notMem_erase _ _,notMem_erase _ _,by simpa using h₁,
    by simpa using h₂⟩,hz,hu.symm⟩


end TwoLine


end Directions.Critical
