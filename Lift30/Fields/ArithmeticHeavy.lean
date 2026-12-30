/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPeriod

/-!
# Endpoint fibres of a product with many representations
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



def Heavy (n : ℕ) (A : Finset ℂ) (h : ℕ) : Prop :=
  ∀ x∈A, 8*n≤25*(tip A x h).card

def NoTwins (A : Finset ℂ) (h : ℕ) : Prop :=
  ∀ x∈A, ∀ y∈A, x^h≠y^h → (x^h)^2≠(y^h)^2

theorem power_cases (hc : (powers A h).card≤2) (hx : x∈A) (hy : y∈A)
    (hn : x^h≠y^h) (hz : z∈A) : z^h=x^h ∨ z^h=y^h := by
  by_cases he : z^h=x^h
  · exact .inl he
  have h₁ := card_erase_add_one (show x^h∈powers A h from mem_image_of_mem _ hx)
  have h₂ : ((powers A h).erase (x^h)).card≤1 := by omega
  exact .inr (card_le_one_iff.mp h₂ (mem_erase.mpr ⟨he,mem_image_of_mem _ hz⟩)
    (mem_erase.mpr ⟨hn.symm,mem_image_of_mem _ hy⟩))

theorem no_twins (hu : UnitSet X) (hv : UnitSet Y) (e : EndPeriod X Y h)
    (hc : (powers X h).card≤2) : NoTwins X h := by
  intro a ha b hb hne he
  obtain ⟨y,hy,h⟩ := e.escapes hu hv ha hne.symm
  rcases power_cases hc ha hb hne hy with hl|hr
  · exact h _ hb (by rw [mul_pow,mul_pow,hl,mul_comm])
  exact h _ ha (by rw [mul_pow,mul_pow,hr,←pow_two,←pow_two,he])

theorem orbit_tip (hu : UnitSet X) (ho : InOrbit X h) (hh : 0<h) (hx : x∈X) :
    tip X x h=X := by
  apply Finset.Subset.antisymm tip_sub
  exact fun y hy => (in_tip hh (unit_ne (hu _ hx))).mpr ⟨hy,ho _ hy _ hx⟩

namespace Rich
variable (o : Rich n X Y) (e : EndPeriod X Y h)
include o e

theorem low_index : (powers (X*Y) h).card≤2 := by
  by_contra! hc
  have := e.pos
  have := o.big_period e
  have := o.short
  have := o.total
  have := Nat.mul_le_mul_right h (show 3≤(powers (X*Y) h).card by omega)
  rw [←o.stable_card e] at this
  omega

theorem few : (powers X h).card+(powers Y h).card≤3 :=
  (o.weight e).trans (Nat.add_le_add_right (o.low_index e) _)

theorem heavy : Heavy n X h := by
  intro x hx
  rcases o.split e with ho|ho
  · rw [orbit_tip o.left ho e.pos hx]
    exact o.count
  exact o.fibre e.pos ho hx

theorem twin_free : NoTwins X h :=
  no_twins o.left o.right e (by have := o.few e;have := powers_pos (h:=h) o.ly;omega)

theorem bound : 32*h≤25*(X.card+Y.card) :=
  (Nat.mul_le_mul_left _ e.le).trans o.short

theorem half (ho : ¬InOrbit X h) : 64*h≤25*(X.card+Y.card) := by
  have hx : 2≤(powers X h).card := by
    by_contra! hl
    exact ho (powers_one (by omega))
  have hy := powers_pos (h:=h) o.ly
  have := o.weight e
  have := Nat.mul_le_mul_right h (show 2≤(powers (X*Y) h).card by omega)
  rw [←o.stable_card e] at this
  have := o.short
  omega

end Rich

theorem inverse_orbit (ho : InOrbit (inverse X) h) : InOrbit X h := by
  intro a ha b hb
  have he := ho _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  rw [inv_pow,inv_pow] at he
  exact inv_injective he

theorem inverse_heavy (hu : UnitSet X) (hh : 0<h) (ho : Heavy n (inverse X) h) :
    Heavy n X h := by
  intro x hx
  apply (ho _ (mem_image_of_mem _ hx)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (·⁻¹) _ inv_injective.injOn
  intro y hy
  obtain ⟨hy,he⟩ := (in_tip hh (inv_ne_zero (unit_ne (hu _ hx)))).mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [inv_pow,inv_pow] at he
  change z⁻¹⁻¹∈tip X x h
  rw [inv_inv]
  exact (in_tip hh (unit_ne (hu _ hx))).mpr ⟨hz,inv_injective he⟩

theorem inverse_twins (ho : NoTwins (inverse X) h) : NoTwins X h := by
  intro x hx y hy hn he
  have ht := ho _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  rw [inv_pow,inv_pow,inv_pow,inv_pow] at ht
  exact ht (fun e => hn (inv_injective e)) (by rw [he])

theorem inverse_powers : (powers (inverse X) h).card=(powers X h).card := by
  rw [←inverse_size (powers X h)]
  unfold inverse powers
  rw [image_image,image_image]
  exact congrArg Finset.card (image_congr fun _ _ => inv_pow ..)

end Directions.BandGap.Lift.Drop.Gram.Window
