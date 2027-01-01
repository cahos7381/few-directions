/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryDichotomy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A horizontal base and three off-line witnesses. -/

namespace Boundary

namespace Tower

open Complex

variable {q : ℝ} {A : Finset ℝ} {z w : ℂ}

def apex (q : ℝ) : ℂ := q⁻¹ • I

@[simp] theorem apex_im (q : ℝ) : (apex q).im = q⁻¹ := by
  simp [apex]

@[simp] theorem apex_re (q : ℝ) : (apex q).re = 0 := by
  simp [apex]

def plane (q : ℝ) (A : Finset ℝ) : Finset ℂ :=
  insert I (insert (I-1) (insert (apex q) (A.image ofReal)))

theorem mem_plane : z ∈ plane q A ↔
    z = I ∨ z = I-1 ∨ z = apex q ∨ ∃ a∈A, (a:ℂ) = z := by
  simp only [plane,mem_insert,mem_image]

theorem horizontal (q : ℝ) {a : ℝ} (ha : a ∈ A) : (a:ℂ) ∈ plane q A :=
  mem_plane.mpr (Or.inr (Or.inr (Or.inr ⟨a,ha,rfl⟩)))

theorem heights (q : ℝ) (A : Finset ℝ) :
    I ∈ plane q A ∧ I-1 ∈ plane q A ∧ apex q ∈ plane q A := by
  simp [plane]

theorem noncollinear (q : ℝ) (h₀ : (0:ℝ)∈A) (h₁ : (1:ℝ)∈A) :
    ¬Collinear ℝ (plane q A : Set ℂ) := by
  intro hc
  have he := collinear_zero hc (horizontal q h₀) (horizontal q h₁) (heights q A).1
  simp [det] at he

theorem plane_card (hq : 1 < q) (A : Finset ℝ) :
    (plane q A).card = A.card + 3 := by
  have hn : 0 < q := by linarith
  have ht := inv_lt_one_of_one_lt₀ hq
  have ha (z : ℂ) (hz : z.im ≠ 0) : z ∉ A.image ofReal := by
    intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact hz (ofReal_im a)
  have hI : I ≠ apex q := fun h => ht.ne (by simpa using congrArg im h.symm)
  have hJ : I-1 ≠ apex q := fun h => ht.ne (by simpa using congrArg im h.symm)
  have hk := ha I (by simp)
  have hl := ha (I-1) (by simp)
  have hm := ha (apex q) (by simp [hn.ne'])
  rw [plane, card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
    card_image_of_injective _ ofReal_injective]
  · exact hm
  · simp [hJ,hl]
  have hx : I ≠ I-1 := fun h => by have hh := congrArg re h; simp at hh
  simp [hI,hk,hx]

theorem section_card (hq : 1 < q) (A : Finset ℝ) :
    (sectionLine (plane q A) 0 1).card = A.card := by
  have hn : 0 < q := by linarith
  have hs : sectionLine (plane q A) 0 1 = A.image ofReal := by
    ext z
    rw [mem_section,mem_plane,mem_image]
    constructor
    · rintro ⟨(rfl|rfl|rfl|h),he⟩
      · simp [det] at he
      · simp [det] at he
      · simp [det,hn.ne'] at he
      exact h
    rintro ⟨a,ha,rfl⟩
    exact ⟨Or.inr (Or.inr (Or.inr ⟨a,ha,rfl⟩)),by simp [det]⟩
  rw [hs,card_image_of_injective _ ofReal_injective]

theorem no_pattern (hq : 1 < q) (A : Finset ℝ) : ¬Pattern (plane q A) 0 1 := by
  rintro ⟨F,hF,h⟩
  have hn : 0 < q := by linarith
  have h₀ : (F 0).im = 0 := (hF 0).mpr (by simp [det])
  have h₁ : (F 1).im = 0 := (hF 1).mpr (by simp [det])
  have hI : (F I).im ≠ 0 := by simp [hF,det]
  have hJ : (F (I-1)).im ≠ 0 := by simp [hF,det]
  have hK : (F (apex q)).im ≠ 0 := by simp [hF,det,hn.ne']
  have hL (x : ℂ) : (F.linear x).im = (F x).im := by
    rw [affine_linear F x,add_im,h₀,add_zero]
  obtain ⟨hi,hj,hk⟩ := heights q A
  rcases h with h|h
  · have hu := (h _ (mem_image_of_mem _ hi)).resolve_left hI
    have hv := (h _ (mem_image_of_mem _ hj)).resolve_left hJ
    have hw : (F (I-1)).im = (F I).im := by
      rw [←hL (I-1),map_sub,sub_im,hL,hL,h₁,sub_zero]
    have he := F.injective (Complex.ext (hv.trans hu.symm) hw)
    simp at he
  have hu := (h _ (mem_image_of_mem _ hi)).resolve_left hI
  have hv := (h _ (mem_image_of_mem _ hk)).resolve_left hK
  have hw : (F (apex q)).im = q⁻¹ * (F I).im := by
    rw [←hL (apex q),apex,map_smul,smul_im,smul_eq_mul,hL]
  have ht := inv_lt_one_of_one_lt₀ hq
  have hp := inv_pos.mpr hn
  rw [hw] at hv
  rcases hu with hu|hu <;> rw [hu] at hv <;> rcases hv with hv|hv <;> linarith

end Tower

end Boundary

end Directions.Critical
