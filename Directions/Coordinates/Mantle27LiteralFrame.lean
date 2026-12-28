module

public import Directions.Coordinates.Mantle27LiteralVertices

/-!
# Real independence of the two affine axes and the inverse coordinate frame
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


variable {P : Finset ℂ} {p q r s u v : ℂ} {m n k : ℕ}

theorem independent_iff_det :
    LinearIndependent ℝ ![u,v] ↔ det u v ≠ 0 := by
  rw [linearIndependent_fin2]
  change (v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u) ↔ det u v ≠ 0
  constructor
  · rintro ⟨hv,h⟩ hd
    have hu : u ≠ 0 := fun he => h 0 (by rw [zero_smul,he])
    obtain ⟨a,ha⟩ := (code_eq_iff hu hv).mp ((code_eq_iff_det hu hv).mpr hd)
    exact h a ha
  intro h
  constructor
  · rintro rfl
    exact h (by simp [det])
  rintro a rfl
  apply h
  simp only [det,smul_re,smul_im,smul_eq_mul]
  ring

theorem independent_frame (L : PlaneMap) :
    LinearIndependent ℝ ![L.linear 1,L.linear I] := by
  rw [linearIndependent_fin2]
  change L.linear I ≠ 0 ∧ ∀ a : ℝ, a • L.linear I ≠ L.linear 1
  refine ⟨L.linear.map_ne_zero_iff.mpr I_ne_zero,?_⟩
  intro a ha
  rw [← map_smul,L.linear.injective.eq_iff] at ha
  have h := congrArg Complex.re ha
  simp at h

theorem vertex_image (L : PlaneMap) (m k : ℕ) :
    L (vertex m k) = L 0 + Real.cos (2 * Real.pi * k / m) • L.linear 1 +
      Real.sin (2 * Real.pi * k / m) • L.linear I := by
  rw [affine_coords L (vertex m k)]
  unfold vertex
  simp only
  abel

theorem frame_exists (o : ℂ) (hi : LinearIndependent ℝ ![u,v]) :
    ∃ L : PlaneMap, ∀ z : ℂ, L z = o + z.re • u + z.im • v := by
  have hd : u.re*v.im-v.re*u.im ≠ 0 := by
    rw [mul_comm v.re]
    exact independent_iff_det.mp hi
  refine ⟨changeAxes _ _ _ _ o.re o.im hd,fun z => ?_⟩
  apply Complex.ext <;>
    simp only [changeAxes_re,changeAxes_im,add_re,add_im,smul_re,smul_im,smul_eq_mul] <;> ring

theorem affine_regular_iff :
    AffineRegularSubset P m ↔ ∃ L : PlaneMap, P.image L ⊆ roots m := by
  constructor
  · rintro ⟨o,u,v,hi,h⟩
    obtain ⟨L,hL⟩ := frame_exists o hi
    refine ⟨L.symm,?_⟩
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk,hp⟩ := h p hp
    have he : p = L (vertex m k) := by rw [hL]; exact hp
    rw [he,L.symm_apply_apply]
    exact vertex_mem hk
  rintro ⟨L,hL⟩
  refine ⟨L.symm 0,L.symm.linear 1,L.symm.linear I,independent_frame L.symm,?_⟩
  intro p hp
  obtain ⟨k,hk,he⟩ := mem_roots_iff.mp (hL (mem_image_of_mem L hp))
  refine ⟨k,hk,?_⟩
  rw [← vertex_image L.symm,he,L.symm_apply_apply]

theorem AffineRegularSubset.card_le (h : AffineRegularSubset P m) : P.card ≤ m := by
  obtain ⟨L,hL⟩ := affine_regular_iff.mp h
  simpa only [card_image_of_injective _ L.injective,roots_card] using card_le_card hL

end Directions.Literal
