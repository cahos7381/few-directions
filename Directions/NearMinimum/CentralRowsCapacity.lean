module

public import Directions.NearMinimum.CentralRowsSize

/-!
# The upper capacity of a linear number of records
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

def capacityLimit (D : ℕ) := max (closureBound 1 D) (3*(D+1))

namespace Config
variable (cfg : Config P I T)
include cfg

theorem whole (hD : 0<D) (hd : 0<d) (ha : P.card ≤ d*I.card)
    (hr : (D-1)*P.card ≤ I.card) (hc : (data P I T).card ≤ D*P.card)
    (hn : closureBound d D < P.card) :
    ∃ (F : PlaneMap), Stage (P.image F) (P.image F) I (transform F T) D (ratio d D) := by
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hn
  obtain ⟨F,X,a₀,_⟩ := cfg.normal hD (by decide : 0<1) hd
    (s:=0) (by simpa using ha) hc hn
  have he := a₀.closed hD (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_image_of_injective _ F.injective])
  exact ⟨F,he ▸ a₀⟩

theorem capacity (hD : 0<D) (hn : capacityLimit D < P.card)
    (hc : (data P I T).card ≤ D*P.card) : I.card ≤ D*P.card := by
  by_contra! hr
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hn
  obtain ⟨F,a₀⟩ := cfg.whole hD (by decide : 0<1)
    (by rw [one_mul];exact (Nat.le_mul_of_pos_left _ hD).trans hr.le)
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans hr.le) hc hn
  apply hr.not_ge
  rw [←card_image_of_injective _ F.injective]
  have hu : 3*(D+1)<(P.image F).card := by rwa [card_image_of_injective _ F.injective]
  obtain ⟨f,hf,hx,_⟩ := a₀.standard
  rcases hf with rfl|rfl|rfl
  · exact Board.upper a₀.cfg (Duo.circle hx) hu a₀.colors_le
  · exact Board.upper a₀.cfg (Duo.para hx) hu a₀.colors_le
  exact Board.upper a₀.cfg (Duo.hyper hx) hu a₀.colors_le

end Config

end CompleteViews

end Directions
