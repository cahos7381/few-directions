module

public import Directions.NearMinimum.ShortRowsLine

/-!
# Products forbidden in every row of a rotation family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

def tile (u v : ℂ) : Finset ℂ := {1,u,v}

theorem legal (hh : 0<h) (hu : u ∈ poly h) (hv : v ∈ poly h) (hx : x ∈ poly h)
    (h₁ : u≠1) (h₂ : v≠1) (h₃ : u≠v) :
    (shapeRow u v x).Proper (poly h) := by
  have hz := unit_ne (roots_unit hh hx)
  refine ⟨hx,mul_mem_roots hh hu hx,mul_mem_roots hh hv hx,?_,?_,?_⟩
  · exact fun he => h₁ (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
  · exact fun he => h₂ (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
  exact fun he => h₃ (mul_right_cancel₀ hz he)

def excluded (a u v : ℂ) := (tile u v).image (fun y => a^2*y)

theorem blocked (ha : x≠0) (he : x*p ∈ excluded x u v) :
    p ∈ (shapeRow u v x).pts := by
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  simp only [tile,mem_insert,mem_singleton] at hy
  simp only [shapeRow,Tri.pts,mem_insert,mem_singleton]
  rw [sq,mul_assoc] at he
  have he' := mul_left_cancel₀ ha he
  rcases hy with rfl|rfl|rfl <;> simp [←he',mul_comm]

theorem count (hh : 0<h) (ha : ∀ a ∈ A, (shapeRow u v a).Proper (poly h))
    (hs : P ⊆ poly h) (hz : S ⊆ poly h) (hw : ∀ a ∈ A, S ⊆ excluded a u v) :
    (charted P (orbit u v A)).card+S.card≤h := by
  have ht : charted P (orbit u v A) ⊆ (poly h \ S).image (bundle u v) := by
    intro w h
    obtain ⟨a,ha',he⟩ := mem_biUnion.mp h
    obtain ⟨a,hm,rfl⟩ := mem_image.mp ha'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    refine mem_image.mpr ⟨a*p,mem_sdiff.mpr ⟨mul_mem_roots hh (ha _ hm).1 (hs hp),?_⟩,
      (read_product hh (ha _ hm) (hs hp) hn (u:=u) (v:=v) rfl rfl).symm⟩
    exact fun h' => hn (blocked (unit_ne (roots_unit hh (ha a hm).1)) (hw a hm h'))
  have hc := card_sdiff_add_card_eq_card hz
  rw [card_roots hh] at hc
  exact (Nat.add_le_add_right ((card_le_card ht).trans card_image_le) _).trans_eq hc

end Library

end CompleteViews

end Directions
