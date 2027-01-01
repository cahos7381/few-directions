/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyNormalize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem Realizes.equiv_iff {k l : FamilyKey} (h : k.Realizes P) (g : l.Realizes Q) :
    (∃ F : PlaneMap, P.image F = Q) ↔ k=l := by
  constructor
  · rintro ⟨F,he⟩
    exact h.unique (g.pull F he)
  rintro rfl
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  refine ⟨F.trans G.symm,?_⟩
  change P.image (G.symm ∘ F) = Q
  rw [←image_image,hF,←hG,image_affine_symm]

theorem of_pencil (h : Bipencil P) : ∃ k : FamilyKey, k.Realizes P := by
  obtain ⟨F,A,ha,hA,hF⟩ := h
  exact ⟨_,(pencilKey_realizes ha hA).pull F hF⟩

theorem of_cross (h : ExponentialCross P) : ∃ k : FamilyKey, k.Realizes P := by
  obtain ⟨F,q,m,n,hq,hm,hn,hF⟩ := h
  exact ⟨_,(crossKey_realizes hq hm hn).pull F hF⟩

theorem of_rows (h : Tricolumnar P) : ∃ k : FamilyKey, k.Realizes P := by
  obtain ⟨F,r,m,n,hr,hF⟩ := h
  exact ⟨_,(rowsKey_realizes hr m n).pull F hF⟩

theorem of_polygon (h : PolygonWithCenter P) :
    (polygon ((P.card-1)/2) (by have := h.1;omega)).Realizes P := by
  have hs := h.1
  obtain ⟨k,hk⟩ := h.2.1
  exact polygon_realizes h (by omega) _

theorem of_four (h : FourFamilies P) : ∃ k : FamilyKey, k.Realizes P := by
  rcases h with ((h|h|h)|h)
  · exact of_pencil h
  · exact of_cross h
  · exact of_rows h
  exact ⟨_,of_polygon h⟩

end FamilyKey

/-- The four infinite families, without any repetitions, including at
the endpoints. The key is unique up to arbitrary real affine equivalence. -/
theorem four_families_iff_unique :
    FourFamilies P ↔ ∃! k : FamilyKey, k.Realizes P := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := FamilyKey.of_four h
    exact ⟨k,hk,fun _ hl => hl.unique hk⟩
  rintro ⟨_,hk,_⟩
  exact hk.four

end Directions.Critical
