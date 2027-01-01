/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

/-- The labels of the original four families can overlap at two very
small polygonal models. -/
def InPencil : FamilyKey → Prop
  | pencil .. => True
  | polygon s _ => s=2
  | _ => False

def InCross : FamilyKey → Prop
  | cross .. => True
  | _ => False

def InRows : FamilyKey → Prop
  | rows .. => True
  | polygon s _ => s=2 ∨ s=3
  | _ => False

def InPolygon : FamilyKey → Prop
  | polygon .. => True
  | _ => False

namespace Realizes

variable {k : FamilyKey} (h : k.Realizes P)
include h

theorem pencil_iff : Bipencil P ↔ k.InPencil := by
  constructor
  · rintro ⟨F,A,ha,hA,hF⟩
    rw [h.unique ((pencilKey_realizes ha hA).pull F hF),pencilKey]
    split <;> simp [InPencil]
  cases k with
  | pencil A h₁ hmin hm =>
    obtain ⟨F,hF⟩ := h
    exact fun _ => ⟨F,A,⟨1,h₁⟩,(Based.pos ⟨h₁,hmin⟩),hF⟩
  | polygon s hs =>
    intro he
    change s=2 at he
    subst s
    obtain ⟨F,hF⟩ := (h.equiv_iff unit_square).mpr rfl
    exact ⟨F,{1},⟨1,based_unit.one⟩,based_unit.pos,hF⟩
  | _ => exact False.elim

theorem cross_iff : ExponentialCross P ↔ k.InCross := by
  constructor
  · rintro ⟨F,q,m,n,hq,hm,hn,hF⟩
    rw [h.unique ((crossKey_realizes hq hm hn).pull F hF)]
    exact trivial
  cases k with
  | cross q m n hq hm hn =>
    obtain ⟨F,hF⟩ := h
    exact fun _ => ⟨F,q,m,n,hq,hm,hm.trans hn,hF⟩
  | _ => exact False.elim

theorem rows_iff : Tricolumnar P ↔ k.InRows := by
  constructor
  · rintro ⟨F,r,m,n,hr,hF⟩
    rw [h.unique ((rowsKey_realizes hr m n).pull F hF),rowsKey]
    split
    · exact trivial
    split
    · change 2+m=2 ∨ 2+m=3
      omega
    exact trivial
  cases k with
  | rows r m n hr hb =>
    obtain ⟨F,hF⟩ := h
    exact fun _ => ⟨F,r,m,n,hr,hF⟩
  | polygon s hs =>
    intro he
    change s=2 ∨ s=3 at he
    rcases he with rfl|rfl
    · obtain ⟨F,hF⟩ := (h.equiv_iff empty_square).mpr rfl
      exact ⟨F,2,0,0,by decide,hF⟩
    obtain ⟨F,hF⟩ := (h.equiv_iff unit_hexagon).mpr rfl
    exact ⟨F,2,1,0,by decide,hF⟩
  | _ => exact False.elim

theorem polygon_iff : PolygonWithCenter P ↔ k.InPolygon := by
  constructor
  · intro hp
    rw [h.unique (of_polygon hp)]
    exact trivial
  cases k with
  | polygon s hs =>
    intro _
    obtain ⟨F,hF⟩ := h
    have hc : P.card=2*s+1 := by
      rw [←card_image_of_injective _ F.injective,hF]
      exact polygon_card hs
    rw [PolygonWithCenter,hc,Nat.add_sub_cancel]
    exact ⟨by omega,⟨s,by omega⟩,F,hF⟩
  | _ => exact False.elim

end Realizes

end FamilyKey

end Directions.Critical
