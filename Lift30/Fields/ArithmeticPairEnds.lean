/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTriple

/-!
# The complete exception when precisely two phases remain
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



theorem powers_union (A B : Finset ℂ) (h : ℕ) :
    powers (A∪B) h=powers A h∪powers B h := image_union ..

theorem thick_lower (hu : UnitSet X) (hh : 0<h)
    (hd : ∀ x∈X,h+2<2*(tip X x h).card) (hn : X.Nonempty) :
    h≤(products X).card := by
  rw [thick_products hu hh hd]
  have hv := card_pos.mpr ((hn.image (fun x => x^h)).mul (hn.image (fun x => x^h)))
  exact Nat.le_mul_of_pos_left _ hv

theorem thick_three (hu : UnitSet X) (hh : 0<h)
    (hd : ∀ x∈X,h+2<2*(tip X x h).card)
    (ht : NoTwins X h) (ho : ¬InOrbit X h) : 3*h≤(products X).card := by
  rw [thick_products hu hh hd]
  exact Nat.mul_le_mul_right _ (three_labels hu ht ho)

theorem RichRows.triple_two (o : RichRows P A M B α β h)
    (hM : M=∅) (hn : 500≤P.card) (hm : (codes P).card≤2*P.card)
    (hc : ¬InOrbit A h ∨ ¬InOrbit B h) : Triple P h := by
  have hf : (powers P h).card≤3 := by
    rw [o.join,hM,union_empty,powers_union]
    exact (card_union_le _ _).trans o.few
  have ht := o.card
  rw [hM,card_empty] at ht
  have h₁ := o.half hc
  have h₂ := o.rich.big_period o.period
  have ha : ∀ x∈A,h+2<2*(tip A x h).card := fun _ hx => by
    have := o.heavyA _ hx
    omega
  have hb : ∀ x∈B,h+2<2*(tip B x h).card := fun _ hx => by
    have := o.heavyB _ hx
    omega
  have h₃ := card_le_card o.fan_sub
  rw [o.fan_card,prod_card P] at h₃
  have h₄ : 4*h≤(products A).card+(products B).card := by
    rcases hc with h|h
    · have := thick_three o.unA o.pos ha o.twinA h
      have := thick_lower o.unB o.pos hb o.right
      omega
    have := thick_three o.unB o.pos hb o.twinB h
    have := thick_lower o.unA o.pos ha o.left
    omega
  have h₅ : P.card≤3*h := by
    have hi := card_le_card (fill_sub o.pos P)
    rw [fill_card o.unit o.pos] at hi
    exact hi.trans (Nat.mul_le_mul_right _ hf)
  have h₆ : P.card≤(A*B).card+h := by
    obtain ⟨hu,hv⟩ := o.cross_le
    rcases o.split with h|h
    · have := h.card o.pos o.unA
      omega
    have := h.card o.pos o.unB
    omega
  exact triple_of o.unit (by omega) hf (by omega) (by omega)

end Directions.BandGap.Lift.Drop.Gram.Window
