module

public import Directions.NearMinimum.ShortRowsRestricted

/-!
# The exact size of a union of complete rotation orbits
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

theorem hull_lift {H Y : Finset ℂˣ} {A W : Finset ℂˣ} (hu : ∀ x ∈ P, ‖x‖=1)
    (h : Hull A (points (Duo.circle hu)) W H Y) :
    P ⊆ coords Y ∧ (∀ x ∈ coords Y, ‖x‖=1) ∧
    ∀ u ∈ Directions.roots H.card, ∀ x ∈ coords Y, u*x ∈ coords Y := by
  have hg := h.group
  refine ⟨(circle_coords hu).symm.subset.trans (coords_mono h.sub),?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,u,hu',rfl⟩ := h.reach y hy
    have h₁ : ‖(u:ℂ)‖=1 := roots_unit (card_pos.mpr hg.nonempty)
      (hg.coords_eq_roots ▸ mem_coords.mpr hu')
    have h₂ : (x:ℂ) ∈ P := (circle_coords hu) ▸ mem_coords.mpr hx
    rw [Units.val_mul,norm_mul,h₁,hu _ h₂,one_mul]
  intro u hu x hx
  rw [←hg.coords_eq_roots] at hu
  obtain ⟨u,hu₀,rfl⟩ := mem_image.mp hu
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  exact mem_coords.mpr (h.invariant u hu₀ x hx₀)

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem single_hull (hsq : SquareBound G) (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card)
    (hc : (colors P I T).card ≤ P.card+s) (hi : i ∈ I) :
    ∃ H Y, Hull (starts c I T (profile c (T i))) (points c)
      (products c I T (profile c (T i))) H Y ∧ I.card≤H.card ∧
      (colors P I T).card=Y.card := by
  obtain ⟨hl,hb⟩ := single cfg c hn hc hi
  obtain ⟨H,Y,h⟩ := orbit_hull cfg c hsq (s:=s) (e₀:=profile c (T i))
    (by rwa [hl]) (by rwa [hb])
  have hw := h.wide
  rw [starts_size cfg,hl] at hw
  have he := h.size
  rw [products_size cfg,hb] at he
  exact ⟨H,Y,h,hw,he⟩

theorem only_circle (hf : Standard f) (hx : ∀ x ∈ P, f x) (hn : 2*s+10<P.card)
    (hr : 2*s+19≤I.card) (hc : (colors P I T).card ≤ P.card+s) :
    ∀ x ∈ P, ‖x‖=1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<I.card by omega)
  rcases hf with rfl|rfl|rfl
  · exact hx
  · obtain ⟨_,_,h,hw,_⟩ := single_hull cfg (Duo.para hx) square_add hn hr hc hi
    have := periods_add h.group
    omega
  obtain ⟨_,_,h,hw,_⟩ := single_hull cfg (Duo.hyper hx) square_real hn hr hc hi
  have := periods_real h.group
  omega


end Board

end CompleteViews

end Directions
