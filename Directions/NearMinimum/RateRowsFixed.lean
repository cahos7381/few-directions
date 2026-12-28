module

public import Directions.NearMinimum.RateRowsTwelve

/-!
# Recognizing a regular polygon by the cost of a full table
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

open Board Rates
variable {K : ℕ}

def regularPolygon (P : Finset ℂ) :=
  ∃ F : PlaneMap, P.image F=Directions.roots P.card

theorem regular_small (hp : 0<P.card) (hr : regularPolygon P) : (codes P).card≤P.card := by
  obtain ⟨F,hF⟩ := hr
  rw [←card_codes_affine F,hF,←cyc_coords hp]
  rw [card_codes_units (cyc_unit hp (Subset.refl _))]
  exact (card_le_card ((restricted_subset _).trans (cyc_group hp).mul_self.subset)).trans_eq
    (cyc_card hp)

theorem flat_polygon (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hc : K+4≤(d+1)*P.card) (he : exactCost P (d*P.card) K) :
    regularPolygon P ↔ K≤d*P.card := by
  obtain ⟨I,T,cfg,hr,rfl⟩ := he
  obtain ⟨F,hu,h,ht⟩ := flat_form cfg hd hn hr hc
  have hF := card_image_of_injective P F.injective
  have hh := (max_lt_iff.mp hn).2
  have ha : (d-1)*P.card+P.card=d*P.card := by rw [←add_one_mul,Nat.sub_add_cancel (by omega : 1≤d)]
  constructor
  · intro hp
    have hX := h.points_pos (Duo.circle hu)
    have hg := (table_count hX hd ht).1
    have hq : ∀ x∈coords (points (Duo.circle hu)), ‖x‖=1 := by rwa [circle_coords]
    have h₁ := all_directions hX hq hg
    rw [circle_coords,card_codes_affine] at h₁
    obtain ⟨S,hs,hk,hb⟩ := ht
    rw [←hb,←hk]
    apply sum_le_card_nsmul
    intro e he
    have hh' := card_le_card (subset_prod (scan_shape hX (hs he)))
    exact hh'.trans (h₁.symm.le.trans (regular_small (by omega) hp))
  intro hK
  have hm : Ample (P.image F) I d := by rw [Ample,hF];constructor <;> omega
  have hh' : (colors (P.image F) I (transform F T)).card≤d*(P.image F).card := by
    rwa [color_move,←size,hF]
  obtain ⟨R,hR,_⟩ := (cfg.move F).polygon hm hh' hu (by rw [hF];omega)
  rw [image_image,hF] at hR
  exact ⟨F.trans R,hR⟩

end CompleteViews

end Directions
