/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalEndpoints

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- Parameters for one representative of each affine class in the four
infinite families. The small coincident models are assigned to one key. -/
inductive FamilyKey where
  | pencil (A : Finset ℝ) (h₁ : 1 ∈ A) (hmin : ∀ x ∈ A, 1 ≤ x) (hm : 2 ≤ A.card)
  | cross (q : ℝ) (m n : ℕ) (hq : 1 < q) (hm : 2 ≤ m) (hn : m ≤ n)
  | rows (r m n : ℕ) (hr : 2 ≤ r) (hb : 3 ≤ r ∨ 2 ≤ m+n)
  | polygon (s : ℕ) (hs : 2 ≤ s)

namespace FamilyKey

def model : FamilyKey → Finset ℂ
  | pencil A _ _ _ => axesModel A {1}
  | cross q m n _ _ _ => axesModel (powers q m) (powers q n)
  | rows r m n _ _ => rowModel r m n
  | polygon s _ => insert 0 (roots (2*s))

def Realizes (k : FamilyKey) (P : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, P.image F = k.model

theorem realizes_self (k : FamilyKey) : k.Realizes k.model :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem polygon_card {s : ℕ} (hs : 2 ≤ s) :
    (insert 0 (roots (2*s))).card = 2*s+1 := by
  have hp : 0 < 2*s := by omega
  have hz : (0:ℂ) ∉ roots (2*s) := fun h => by
    have := roots_unit hp h
    simp at this
  rw [card_insert_of_notMem hz,card_roots hp]

theorem polygon_model {s : ℕ} (hs : 2 ≤ s) :
    PolygonWithCenter (insert 0 (roots (2*s))) := by
  rw [PolygonWithCenter,polygon_card hs,Nat.add_sub_cancel]
  exact ⟨by omega,⟨s,by omega⟩,AffineEquiv.refl ℝ ℂ,image_id⟩

theorem model_critical (k : FamilyKey) : Critical k.model := by
  cases k with
  | pencil A h₁ hmin hm =>
    exact pencil_critical (fun _ h => zero_lt_one.trans_le (hmin _ h)) ⟨1,h₁⟩
  | cross q m n hq hm hn =>
    exact cross_critical hq (by omega : 0 < m) (by omega : 0 < n)
  | rows r m n hr hb => exact row_critical hr m n
  | polygon s hs => exact (polygon_model hs).critical

theorem Realizes.critical {k : FamilyKey} {P : Finset ℂ} (h : k.Realizes P) :
    Critical P := by
  obtain ⟨_,he⟩ := h
  exact critical_of_image he k.model_critical

end FamilyKey

end Directions.Critical
