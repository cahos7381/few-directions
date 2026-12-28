module

public import Directions.NearMinimum.RidgeRowsRepresent

/-!
# From group symmetries to Euclidean rotations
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

theorem acts (c : Duo.Parameters P G) (ha : a' ∈ points c)
    (hu : b' ∈ periods (points c) a') (hx : x ∈ P) :
    b'*c.point x ∈ points c := by
  exact ((period_mem ha).mp hu) ▸ mem_translate (mem_image_of_mem c.point hx)

theorem period_card (c : Duo.Parameters P G) (ha : a' ∈ points c) :
    (periods (points c) a').card ≤ P.card := by
  have h := card_le_card (period_orbit ha ha)
  rwa [card_translate,points_size] at h

theorem point_scale {u : ℂˣ} (h : ∀ x ∈ P, ‖x‖=1) (hx : x ∈ P) (hy : y ∈ P)
    (he : u*(Duo.circle h).point x=(Duo.circle h).point y) :
    (u:ℂ)*x=y := by
  have hh := congrArg Units.val he
  change ↑(u*Duo.lift x)=((Duo.lift y:ℂˣ):ℂ) at hh
  rwa [Units.val_mul,Duo.lift_val (unit_ne (h _ hx)),Duo.lift_val (unit_ne (h _ hy))] at hh

theorem converts {u : ℂˣ} (h : ∀ x ∈ P, ‖x‖=1) (ha : a.Proper P) (hb : b.Proper P)
    (he : u*(Duo.circle h).point b.a=(Duo.circle h).point a.a ∧
      u*(Duo.circle h).point b.b=(Duo.circle h).point a.b ∧
      u*(Duo.circle h).point b.c=(Duo.circle h).point a.c) : a=rotateTri u b := by
  have h₁ := point_scale h hb.1 ha.1 he.1
  have h₂ := point_scale h hb.2.1 ha.2.1 he.2.1
  have h₃ := point_scale h hb.2.2.1 ha.2.2.1 he.2.2
  cases a
  simp [rotateTri,h₁,h₂,h₃]

theorem cyclic (cfg : Config P I T) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (h : ∀ x ∈ P, ‖x‖=1) :
    ∃ l, l≤P.card ∧ I.card≤D*l ∧ modelRows P I T l D := by
  let c := Duo.circle h
  obtain ⟨a,ha,_,hl⟩ := symmetry_size cfg c square_bound_units hs hc
  let H := periods (points c) a
  have hg : IsFiniteSubgroup H := period_group ha
  refine ⟨H.card,period_card c ha,hl,h,?_,?_⟩
  · intro u hu x hx
    rw [←hg.coords_eq_roots] at hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := (point_mem _ _).mp (acts c ha hv hx)
    rwa [point_scale h hx hy he.symm]
  obtain ⟨M,hm,hl',hM⟩ := representatives_of c I T
  refine ⟨M,hm,hl'.trans (labels_bound cfg c hs.1 hc),?_⟩
  intro i hi
  obtain ⟨j,hj,hh⟩ := hM i hi
  obtain ⟨u,hu,he⟩ := rotate_class cfg c square_bound_units hs hc ha hi (hm hj) hh
  refine ⟨j,hj,u,?_,converts h (cfg.proper i hi) (cfg.proper j (hm hj)) he⟩
  rw [←hg.coords_eq_roots]
  exact mem_coords.mpr hu

end Board

end CompleteViews

end Directions
