module

public import Directions.Occupancy.Counterexample

/-!
# The real affine invariances used in the reduction

These lemmas allow us to normalize conics without assuming in advance
that the interior point of the original set has a specified image.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

abbrev PlaneMap := ℂ ≃ᵃ[ℝ] ℂ

def multiplyBy (z : ℂ) (hz : z ≠ 0) : PlaneMap :=
  ((LinearEquiv.smulOfNeZero ℂ ℂ z hz).restrictScalars ℝ).toAffineEquiv

@[simp] theorem multiplyBy_apply (z : ℂ) (hz : z ≠ 0) (x : ℂ) :
    multiplyBy z hz x = z * x := rfl

variable {P Q : Finset ℂ} {x y z p : ℂ}

theorem affine_linear (F : PlaneMap) (x : ℂ) : F x = F.linear x + F 0 := by
  have he := F.map_vadd (0 : ℂ) x
  change F (x + 0) = F.linear x + F 0 at he
  rwa [add_zero] at he

theorem affine_sub (F : PlaneMap) (x y : ℂ) : F x - F y = F.linear (x - y) := by
  rw [affine_linear F x, affine_linear F y, add_sub_add_right_eq_sub, map_sub]

theorem code_affine_iff (F : PlaneMap) {a b c d : ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    code (F a - F b) = code (F c - F d) ↔ code (a - b) = code (c - d) := by
  rw [code_eq_iff (sub_ne_zero.mpr (F.injective.ne hab)) (sub_ne_zero.mpr (F.injective.ne hcd)),
    code_eq_iff (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd), affine_sub, affine_sub]
  exact exists_congr fun r => by rw [← map_smul, F.linear.injective.eq_iff]

theorem General.image_affine (hg : General P) (F : PlaneMap) : General (P.image F) := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
  have hab := ne_of_apply_ne F hxy
  have hac := ne_of_apply_ne F hxz
  have hbc := ne_of_apply_ne F hyz
  rw [collinear_iff_code hxy hxz, code_affine_iff F hab.symm hac.symm,
    ← collinear_iff_code hab hac]
  exact hg _ ha _ hb _ hc hab hac hbc

theorem codes_affine (F : PlaneMap) (P : Finset ℂ) :
    codes (P.image F) = P.offDiag.image (fun ab => code (F ab.1 - F ab.2)) := by
  ext z
  rw [mem_codes, mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hn, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, ne_of_apply_ne F hn⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp h
    exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb, F.injective.ne hn, rfl⟩

theorem card_codes_affine (F : PlaneMap) (P : Finset ℂ) :
    (codes (P.image F)).card = (codes P).card := by
  rw [codes_affine]
  exact card_image_eq_of_fibers fun _ hi _ hj =>
    code_affine_iff F (mem_offDiag.mp hi).2.2 (mem_offDiag.mp hj).2.2

theorem card_lines_affine (F : PlaneMap) (P : Finset ℂ) :
    (lines (P.image F)).card = (lines P).card := by
  rw [card_lines, card_lines, card_codes_affine]

theorem affine_comb (F : PlaneMap) (x y : ℂ) {r s : ℝ} (he : r + s = 1) :
    F (r • x + s • y) = r • F x + s • F y := by
  rw [affine_linear, affine_linear F x, affine_linear F y, map_add, map_smul, map_smul,
    smul_add, smul_add, add_add_add_comm (r • F.linear x), ← add_smul, he, one_smul]

theorem affine_segment (F : PlaneMap) (h : z ∈ openSegment ℝ x y) :
    F z ∈ openSegment ℝ (F x) (F y) := by
  obtain ⟨a, b, ha, hb, he, rfl⟩ := h
  exact ⟨a, b, ha, hb, he, (affine_comb F x y he).symm⟩

theorem affine_hull (F : PlaneMap) (P : Finset ℂ) :
    F '' (convexHull ℝ (P : Set ℂ)) = convexHull ℝ (↑(P.image F) : Set ℂ) := by
  rw [coe_image]
  exact F.toAffineMap.image_convexHull _

def Vertex (P : Finset ℂ) (x : ℂ) : Prop := x ∈ (convexHull ℝ (P : Set ℂ)).extremePoints ℝ

theorem Vertex.mem (hv : Vertex P x) : x ∈ P := extremePoints_convexHull_subset hv

theorem Vertex.image_affine (hv : Vertex P x) (F : PlaneMap) : Vertex (P.image F) (F x) := by
  unfold Vertex
  rw [← affine_hull]
  refine ⟨Set.mem_image_of_mem _ hv.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hs
  have hseg := affine_segment F.symm hs
  simp only [AffineEquiv.symm_apply_apply] at hseg
  exact congrArg F (hv.2 ha hb hseg)

@[simp] theorem image_affine_symm (F : PlaneMap) (P : Finset ℂ) :
    (P.image F).image F.symm = P := by
  simp [image_image, Function.comp_def]

theorem vertex_iff (F : PlaneMap) : Vertex (P.image F) (F x) ↔ Vertex P x := by
  refine ⟨fun h => ?_, fun h => h.image_affine F⟩
  simpa using h.image_affine F.symm

theorem SingleInterior.not_vertex (hi : SingleInterior P p) : ¬Vertex P p :=
  fun he => Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi.2.1 he

theorem SingleInterior.vertex (hi : SingleInterior P p) (hx : x ∈ P) (hne : x ≠ p) :
    Vertex P x := by
  unfold Vertex
  rw [hi.2.2]
  exact mem_erase.mpr ⟨hne, hx⟩

theorem SingleInterior.not_ellipse (hi : SingleInterior P p) : ¬OnEllipse P := by
  rintro ⟨F, hF⟩
  apply hi.not_vertex
  rw [← vertex_iff F]
  apply extreme_of_unit _ (mem_image_of_mem F hi.1) (hF _ hi.1)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (hF _ hx).le

end Directions
