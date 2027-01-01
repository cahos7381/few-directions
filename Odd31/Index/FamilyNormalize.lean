/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyCorners

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

def normalized (A : Finset ℝ) (ha : A.Nonempty) :=
  A.image (fun x => x/A.min' ha)

theorem normalized_based (ha : A.Nonempty) (hA : Pos A) : Based (normalized A ha) := by
  have hp := hA _ (A.min'_mem ha)
  refine ⟨mem_image.mpr ⟨_,A.min'_mem ha,div_self hp.ne'⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (one_le_div hp).mpr (A.min'_le _ hy)

theorem normalized_card (ha : A.Nonempty) (hA : Pos A) : (normalized A ha).card = A.card :=
  card_image_of_injective _ (fun _ _ h =>
    (div_left_inj₀ (hA _ (A.min'_mem ha)).ne').mp h)

theorem normalized_image (ha : A.Nonempty) (hA : Pos A) :
    ∃ F : PlaneMap, (axesModel A {1}).image F = axesModel (normalized A ha) {1} := by
  have hp := hA _ (A.min'_mem ha)
  refine ⟨resize hp zero_lt_one,?_⟩
  rw [resize_axes]
  simp [normalized]

/-- Normalize every positive pencil, including the square endpoint. -/
def pencilKey (A : Finset ℝ) (ha : A.Nonempty) (hA : Pos A) : FamilyKey :=
  if hm : 2 ≤ A.card then
    pencil (normalized A ha) (normalized_based ha hA).one (normalized_based ha hA).min
      (by rw [normalized_card ha hA];exact hm)
  else polygon 2 (by decide)

theorem pencilKey_realizes (ha : A.Nonempty) (hA : Pos A) :
    (pencilKey A ha hA).Realizes (axesModel A {1}) := by
  obtain ⟨F,hF⟩ := normalized_image ha hA
  rw [pencilKey]
  split
  · exact ⟨F,hF⟩
  rename_i hm
  have he : normalized A ha = {1} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (normalized_based ha hA).one)
    rw [normalized_card ha hA,card_singleton]
    omega
  rw [he] at hF
  exact unit_square.pull F hF

/-- Sort the two exponential arms by cardinality. -/
def crossKey (q : ℝ) (m n : ℕ) (hq : 1 < q) (hm : 2 ≤ m) (hn : 2 ≤ n) : FamilyKey :=
  cross q (min m n) (max m n) hq (le_min hm hn) (by omega)

theorem crossKey_realizes (hq : 1 < q) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (crossKey q m n hq hm hn).Realizes (axesModel (powers q m) (powers q n)) := by
  change ∃ F : PlaneMap, (axesModel (powers q m) (powers q n)).image F =
    axesModel (powers q (min m n)) (powers q (max m n))
  rcases le_total m n with he|he
  · rw [min_eq_left he,max_eq_right he]
    exact ⟨AffineEquiv.refl ℝ ℂ,image_id⟩
  rw [min_eq_right he,max_eq_left he]
  exact ⟨_,swap_axes_model _ _⟩

/-- The three exceptional row endpoints are the square, the hexagon,
and the presentation by two outer triples and a singleton centre. -/
def rowsKey (r m n : ℕ) (hr : 2 ≤ r) : FamilyKey :=
  if hb : 3 ≤ r ∨ 2 ≤ m+n then rows r m n hr hb
  else if n = 0 then polygon (2+m) (by omega)
  else rows 3 0 0 (by decide) (by decide)

theorem rowsKey_realizes (hr : 2 ≤ r) (m n : ℕ) :
    (rowsKey r m n hr).Realizes (rowModel r m n) := by
  rw [rowsKey]
  split
  · exact ⟨AffineEquiv.refl ℝ ℂ,image_id⟩
  rename_i hb
  have he : r=2 := by omega
  subst r
  split
  · rename_i hn
    exact small_rows_polygon (by omega) hn
  have he : m=0 := by omega
  have he' : n=1 := by omega
  subst m n
  exact half_to_three

end FamilyKey

end Directions.Critical
