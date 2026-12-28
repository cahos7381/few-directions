module

public import Directions.NearMinimum.RidgeRowsReal

/-!
# Excluding the open real conics and recovering the polygon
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

theorem point_mem (c : Duo.Parameters P G) (u : G) :
    u ∈ points c ↔ ∃ x ∈ P, c.point x=u := mem_image

theorem orbit_mem (c : Duo.Parameters P G) (u : G) (H : Finset G)
    (he : translate u H=points c) (v : G) :
    (∃ x ∈ H, u*x=v) ↔ v ∈ points c := by rw [←mem_translate_iff,he]

theorem circle_coords (h : ∀ x ∈ P, ‖x‖=1) : coords (points (Duo.circle h)) = P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := (point_mem _ _).mp hu
    exact (Duo.lift_val (unit_ne (h _ hy))).symm ▸ hy
  intro x hx
  exact mem_image.mpr ⟨_,(point_mem _ _).mpr ⟨x,hx,rfl⟩,Duo.lift_val (unit_ne (h _ hx))⟩

theorem entire (h : ∀ x ∈ P, ‖x‖=1) (cfg : Config P I T) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (hd : D*P.card < 2*I.card) :
    ∃ F : PlaneMap, P=(Directions.roots P.card).image F := by
  obtain ⟨u,_,H,hH,hh,he⟩ := one_orbit cfg (Duo.circle h) square_bound_units hs hc hd
  refine ⟨Symmetry.rotation (u:ℂ),?_⟩
  have ht : translate u H=points (Duo.circle h) := by
    ext v
    rw [mem_translate_iff]
    exact orbit_mem _ _ _ he v
  have hp := congrArg coords ht
  rw [hH.coords_translate,hh,circle_coords] at hp
  rw [←hp]
  rw [show (layer P.card ↑u).card=P.card by rw [hp]]
  unfold layer
  exact image_congr (fun _ _ => (Symmetry.rotation_apply u.ne_zero _).symm)

end Board

namespace Stage
variable (a₀ : Stage P P I T D Q)
include a₀

theorem circle (hs : Board.Ample P I D) : ∀ x ∈ P, ‖x‖=1 := by
  obtain ⟨f,hf,hx,_⟩ := a₀.standard
  rcases hf with rfl|rfl|rfl
  · exact hx
  · obtain ⟨u,hu,hh,_⟩ := Board.symmetry_size a₀.cfg (Duo.para hx)
      Board.square_add hs a₀.colors_le
    have := Board.periods_add (Board.period_group hu)
    omega
  obtain ⟨u,hu,hh,_⟩ := Board.symmetry_size a₀.cfg (Duo.hyper hx)
    Board.square_real hs a₀.colors_le
  have := Board.periods_real (Board.period_group hu)
  omega

end Stage

namespace Board

end Board

end CompleteViews

end Directions
