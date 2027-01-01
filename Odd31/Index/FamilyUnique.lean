/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyCross
public import Odd31.Index.FamilyLight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem pencil_nongeneral (hA : Based A) (hm : 2 ≤ A.card) :
    ¬ General ((axesModel A {1}).erase 0) :=
  heavy_nongeneral hA.pos hm _

theorem cross_nongeneral (hq : 1 < q) (hm : 2 ≤ m) (n : ℕ) :
    ¬ General ((axesModel (powers q m) (powers q n)).erase 0) :=
  heavy_nongeneral (Pos.powers hq _) (by rw [powers_card hq];exact hm) _

/-- The reduced model parameters are invariants of arbitrary invertible
real affine maps, including maps reversing the orientation. -/
theorem unique {k l : FamilyKey} (h : Match k.model l.model F) : k=l := by
  cases k with
  | pencil A ha hmin hm =>
    have hA : Based A := ⟨ha,hmin⟩
    cases l with
    | pencil B hb hmin' hm' =>
      have he := pencil_unique h hA ⟨hb,hmin'⟩
      subst B
      rfl
    | cross q m n hq hi hj =>
      exact (pencil_no_cross h hA hq hi (hi.trans hj)).elim
    | rows r m n hr hb => exact (rows_no_axes h.symm hr hb).elim
    | polygon s hs => exact (h.no_polygon hs (pencil_nongeneral hA hm)).elim
  | cross q m n hq hm hn =>
    cases l with
    | pencil B hb hmin' hm' =>
      exact (pencil_no_cross h.symm ⟨hb,hmin'⟩ hq hm (hm.trans hn)).elim
    | cross t i j ht hi hj =>
      obtain ⟨he,h₁,h₂⟩ := cross_unique h hq hm hn ht hi hj
      subst t i j
      rfl
    | rows r i j hr hb => exact (rows_no_axes h.symm hr hb).elim
    | polygon s hs => exact (h.no_polygon hs (cross_nongeneral hq hm n)).elim
  | rows r m n hr hb =>
    cases l with
    | pencil B hc hmin hi => exact (rows_no_axes h hr hb).elim
    | cross t i j ht hi hj => exact (rows_no_axes h hr hb).elim
    | rows s i j hs hc =>
      obtain ⟨he,h₁,h₂⟩ := rows_unique h hr hb hs hc
      subst s i j
      rfl
    | polygon s hs => exact (h.no_polygon hs (rows_nongeneral hb)).elim
  | polygon s hs =>
    cases l with
    | pencil A ha hmin hm =>
      exact (h.symm.no_polygon hs (pencil_nongeneral ⟨ha,hmin⟩ hm)).elim
    | cross q m n hq hm hn => exact (h.symm.no_polygon hs (cross_nongeneral hq hm n)).elim
    | rows r m n hr hb => exact (h.symm.no_polygon hs (rows_nongeneral hb)).elim
    | polygon t ht =>
      have he := h.card
      rw [model,model,polygon_card hs,polygon_card ht] at he
      have he' : s=t := by omega
      subst t
      rfl

theorem Realizes.unique {k l : FamilyKey} (h : k.Realizes P) (g : l.Realizes P) :
    k=l := by
  obtain ⟨_,hh⟩ := match_of_realizes h g
  exact FamilyKey.unique hh

theorem model_equiv_iff (k l : FamilyKey) :
    (∃ F : PlaneMap, k.model.image F = l.model) ↔ k=l := by
  refine ⟨fun h => k.realizes_self.unique h,?_⟩
  rintro rfl
  exact k.realizes_self

end FamilyKey

end Directions.Critical
