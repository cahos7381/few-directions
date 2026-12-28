module

public import Directions.Occupancy.ConicPull
public import Directions.Occupancy.Grid
public import Directions.Occupancy.Monotone

/-!
# Extracting an ordered convex chain from the hull

A generic shear separates all first coordinates. Each extreme point has to
be a bottom or top endpoint of its vertical section. Choose the larger part
and reflect if necessary. In increasing x-order all turns are positive.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {x y z : ℂ} {P V S : Finset ℂ}

theorem shear_separates (P : Finset ℂ) :
    ∃ F : PlaneMap, Set.InjOn Complex.re (↑(P.image F) : Set ℂ) := by
  let slopes := (P ×ˢ P).image (fun p => (p.2.re - p.1.re) / (p.1.im - p.2.im))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset slopes
  let F := changeAxes 1 t 0 1 0 0 (by norm_num)
  refine ⟨F, ?_⟩
  intro x hx y hy he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  simp only [F, changeAxes_re, one_mul, add_zero] at he
  by_cases h : u.im = v.im
  · rw [h] at he
    exact congrArg F (Complex.ext (add_right_cancel he) h)
  · exfalso
    apply ht
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩,
      (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)⟩

def Bottom (P : Finset ℂ) (x : ℂ) : Prop :=
  ∀ w ∈ convexHull ℝ (P : Set ℂ), w.re = x.re → x.im ≤ w.im

def Top (P : Finset ℂ) (x : ℂ) : Prop :=
  ∀ w ∈ convexHull ℝ (P : Set ℂ), w.re = x.re → w.im ≤ x.im

theorem vertical_segment (hx : x.re = y.re) (hz : z.re = y.re)
    (hxy : x.im < y.im) (hyz : y.im < z.im) : y ∈ openSegment ℝ x z := by
  have hp := sub_pos.mpr (lt_trans hxy hyz)
  refine ⟨(z.im - y.im) / (z.im - x.im), (y.im - x.im) / (z.im - x.im),
    div_pos (sub_pos.mpr hyz) hp, div_pos (sub_pos.mpr hxy) hp, ?_, ?_⟩
  · field_simp
    ring
  · apply Complex.ext
    · simp only [add_re, smul_re, smul_eq_mul, hx, hz]
      field_simp
      ring
    · simp only [add_im, smul_im, smul_eq_mul]
      field_simp
      ring

theorem Vertex.bottom_or_top (hv : Vertex P y) : Bottom P y ∨ Top P y := by
  by_contra! h
  obtain ⟨hb, ht⟩ := h
  unfold Bottom at hb
  unfold Top at ht
  push Not at hb ht
  obtain ⟨x, hx, hx', hl⟩ := hb
  obtain ⟨z, hz, hz', hr⟩ := ht
  have he := hv.2 hx hz (vertical_segment hx' hz' hl hr)
  exact hl.ne (congrArg Complex.im he)

theorem section_at (hx : x ∈ P) (hz : z ∈ P) (hxy : x.re < y.re) (hyz : y.re < z.re) :
    ∃ w ∈ convexHull ℝ (P : Set ℂ), w.re = y.re ∧
      turn x y z = (z.re - x.re) * (w.im - y.im) := by
  have hp := sub_pos.mpr (lt_trans hxy hyz)
  let a := (z.re - y.re) / (z.re - x.re)
  let b := (y.re - x.re) / (z.re - x.re)
  have ha : 0 < a := div_pos (sub_pos.mpr hyz) hp
  have hb : 0 < b := div_pos (sub_pos.mpr hxy) hp
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  refine ⟨a • x + b • z, (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hz) ha.le hb.le hab, ?_, ?_⟩
  · simp only [add_re, smul_re, smul_eq_mul, a, b]
    field_simp
    ring
  · simp only [turn, det, sub_re, sub_im, add_im, smul_im, smul_eq_mul, a, b]
    field_simp
    ring

theorem turn_of_bottom (hg : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x.re < y.re) (hyz : y.re < z.re) (hb : Bottom P y) : 0 < turn x y z := by
  obtain ⟨w, hw, he, hd⟩ := section_at hx hz hxy hyz
  have hn := hg.turn_ne hx hy hz (ne_of_apply_ne _ hxy.ne)
    (ne_of_apply_ne _ (lt_trans hxy hyz).ne) (ne_of_apply_ne _ hyz.ne)
  refine lt_of_le_of_ne ?_ hn.symm
  rw [hd]
  exact mul_nonneg (sub_nonneg.mpr (hxy.trans hyz).le) (sub_nonneg.mpr (hb w hw he))

theorem turn_of_top (hg : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x.re < y.re) (hyz : y.re < z.re) (ht : Top P y) : turn x y z < 0 := by
  obtain ⟨w, hw, he, hd⟩ := section_at hx hz hxy hyz
  have hn := hg.turn_ne hx hy hz (ne_of_apply_ne _ hxy.ne)
    (ne_of_apply_ne _ (lt_trans hxy hyz).ne) (ne_of_apply_ne _ hyz.ne)
  refine lt_of_le_of_ne ?_ hn
  rw [hd]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hxy.trans hyz).le)
    (sub_nonpos.mpr (ht w hw he))

structure Chain (S : Finset ℂ) : Prop where
  inj : Set.InjOn Complex.re ↑S
  bends : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.re < y.re → y.re < z.re → 0 < turn x y z

def flipY : PlaneMap := changeAxes 1 0 0 (-1) 0 0 (by norm_num)

@[simp] theorem flipY_re (x : ℂ) : (flipY x).re = x.re := by simp [flipY]

theorem turn_flip (x y z : ℂ) : turn (flipY x) (flipY y) (flipY z) = -turn x y z := by
  unfold turn flipY
  rw [det_affine]
  norm_num

theorem chain_of_top (hg : General P) (hs : S ⊆ P)
    (hi : Set.InjOn Complex.re ↑P) (ht : ∀ x ∈ S, Top P x) : Chain (S.image flipY) := by
  constructor
  · intro x hx y hy he
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    exact congrArg flipY (hi (hs hx') (hs hy') (by simpa using he))
  · intro x hx y hy z hz hxy hyz
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hz
    simp only [flipY_re] at hxy hyz
    rw [turn_flip]
    exact neg_pos.mpr (turn_of_top hg (hs hx') (hs hy') (hs hz') hxy hyz (ht y hy'))

theorem extract_chain (hg : General P) (hv : ∀ x ∈ V, Vertex P x) :
    ∃ (F : PlaneMap) (S : Finset ℂ), S ⊆ P.image F ∧ V.card ≤ 2 * S.card ∧ Chain S := by
  obtain ⟨F, hf⟩ := shear_separates P
  have hv' : ∀ y ∈ V.image F, Vertex (P.image F) y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hv _ hx).image_affine F
  obtain ⟨S, hs, hc, hcase⟩ := Grid.split (V.image F) (Bottom (P.image F))
  rw [card_image_of_injective _ F.injective] at hc
  have ht : S ⊆ P.image F := fun _ h => (hv' _ (hs h)).mem
  rcases hcase with hb | hu
  · exact ⟨F, S, ht, hc, hf.mono (coe_subset.mpr ht),
      fun _ hx _ hy _ hz hxy hyz =>
        turn_of_bottom (hg.image_affine F) (ht hx) (ht hy) (ht hz) hxy hyz (hb _ hy)⟩
  · have htop : ∀ x ∈ S, Top (P.image F) x :=
      fun x hx => (hv' x (hs hx)).bottom_or_top.resolve_left (hu _ hx)
    refine ⟨F.trans flipY, S.image flipY, ?_,
      by rwa [card_image_of_injective _ flipY.injective], chain_of_top (hg.image_affine F) ht hf htop⟩
    have hle := image_mono flipY ht
    rw [image_image] at hle
    exact hle

end Directions
