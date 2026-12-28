module

public import Directions.NearMinimum.SharpRowsCoset

/-!
# Normalizing the entire extremal set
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

theorem whole_layer (c : Duo.Parameters P G) (L : Finset G) (z : G)
    (hs : points c ⊆ translate z L) : ∀ x ∈ P, ∃ y ∈ L, z*y=c.point x :=
  fun _ hx => mem_translate_iff.mp (hs (mem_image_of_mem _ hx))

theorem forced_circle (hu : ∀ x ∈ P, ‖x‖=1) (cfg : Config P I T) (hd : 2≤D)
    (hk : 1≤k) (hl : k≤3) (hs : Last P I D)
    (hc : (colors P I T).card+k ≤ D*P.card)
    (hr : topRows P.card D k ≤ I.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (P.card+puncture P.card D k) := by
  obtain ⟨H,z,hg,he,hx⟩ := extremal_coset cfg (Duo.circle hu) square_bound_units hd hk hl hs hc hr
  refine ⟨(multiplyBy z z.ne_zero).symm,?_⟩
  rw [←he,←hg.coords_eq_roots]
  apply image_subset_iff.mpr
  intro x hx'
  obtain ⟨y,hy,h⟩ := whole_layer _ _ _ hx x hx'
  apply mem_image.mpr
  refine ⟨y,hy,?_⟩
  apply (multiplyBy z z.ne_zero).injective
  rw [AffineEquiv.apply_symm_apply,multiplyBy_apply,←Units.val_mul,h]
  exact Duo.lift_val (unit_ne (hu _ hx'))

end Board

open Board

theorem inside_polygon (cfg : Config P I T) (hD : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hn : gapThreshold D < P.card) (hc : (data P I T).card+k ≤ D*P.card)
    (hr : topRows P.card D k ≤ I.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (P.card+puncture P.card D k) := by
  have hb : (D-1)*P.card<I.card := by
    have := extra_bound (n:=P.card) (D:=D) hk hl
    unfold topRows at hr
    omega
  have ha : P.card ≤ 1*I.card := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans hb.le
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  obtain ⟨F,g⟩ := cfg.whole (by omega : 0<D) (by decide : 0<1) ha hb.le
    (by omega : (data P I T).card ≤ D*P.card) (lt_of_le_of_lt (le_max_left ..) hn)
  have he := card_image_of_injective P F.injective
  have hs : Last (P.image F) I D := by rw [Last,he];exact ⟨hq,hb⟩
  have hc' : (colors (P.image F) I (transform F T)).card+k ≤ D*(P.image F).card := by
    rwa [color_move,←size,he]
  rw [←he] at hr ⊢
  obtain ⟨f,hf,hx,_⟩ := g.standard
  rcases hf with rfl|rfl|rfl
  · obtain ⟨R,hR⟩ := forced_circle hx g.cfg hD hk hl hs hc' hr
    refine ⟨F.trans R,?_⟩
    rw [image_image] at hR
    exact hR
  · obtain ⟨H,_,hg,hh,_⟩ := extremal_coset g.cfg (Duo.para hx) square_add hD hk hl hs hc' hr
    have := periods_add hg
    omega
  obtain ⟨H,_,hg,hh,_⟩ := extremal_coset g.cfg (Duo.hyper hx) square_real hD hk hl hs hc' hr
  have := periods_real hg
  omega


end CompleteViews

end Directions
