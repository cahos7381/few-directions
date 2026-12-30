/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticRich

/-!
# Rich products occupy at most two cosets of their stabilizer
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



def powers (X : Finset ℂ) (h : ℕ) := X.image (·^h)

theorem powers_one (hc : (powers X h).card≤1) : InOrbit X h := by
  intro a ha b hb
  exact card_le_one_iff.mp hc (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

theorem shared_class (hu : UnitSet X) (hv : UnitSet Y) (hh : 0<h) (hy : InOrbit Y h)
    (hx : x∈X) (hy' : y∈Y) : occur X Y (x*y)⊆tip X x h := by
  intro a ha
  obtain ⟨ha',hw⟩ := mem_filter.mp ha
  have ht := hy _ hw _ hy'
  rw [div_pow,mul_pow,div_eq_iff (pow_ne_zero _ (unit_ne (hu _ ha'))),mul_comm (y^h)] at ht
  exact (in_tip hh (unit_ne (hu _ hx))).mpr
    ⟨ha',(mul_right_cancel₀ (pow_ne_zero _ (unit_ne (hv _ hy'))) ht).symm⟩

theorem powers_pos (hn : X.Nonempty) : 0<(powers X h).card :=
  card_pos.mpr (hn.image _)

namespace Rich
variable (o : Rich n X Y) (e : EndPeriod X Y h)
include o

theorem fibre (hh : 0<h) (hy : InOrbit Y h) (hx : x∈X) :
    8*n≤25*(tip X x h).card := by
  obtain ⟨y,hy'⟩ := o.ly
  exact (o.dense _ (mul_mem_mul hx hy')).trans (Nat.mul_le_mul_left _ (card_le_card
    (shared_class o.left o.right hh hy hx hy')))

theorem two_cover (hd : 25*h<8*n) (hh : 0<h) (hx : (powers X h).card≤2) :
    (powers (X*Y) h).card ≤ (powers Y h).card := by
  obtain ⟨a,ha⟩ := o.lx
  have hm : powers (X*Y) h⊆(powers Y h).image (a^h*·) := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have ex : ∃ x∈occur X Y c,x^h=a^h := by
      by_contra! he
      have hu : InOrbit (occur X Y c) h := by
        have hs : powers (occur X Y c) h⊆(powers X h).erase (a^h) := by
          intro u hu
          obtain ⟨x,hx',rfl⟩ := mem_image.mp hu
          exact mem_erase.mpr ⟨he _ hx',mem_image_of_mem _ (mem_filter.mp hx').1⟩
        have := card_erase_add_one (show a^h∈powers X h from mem_image_of_mem _ ha)
        have := card_le_card hs
        exact powers_one (by omega)
      have := hu.card hh (fun _ ht => o.left _ (mem_filter.mp ht).1)
      have := o.dense _ hc
      omega
    obtain ⟨x,hx',he⟩ := ex
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_filter.mp hx').2,by
      rw [←he,←mul_pow,mul_div_cancel₀ _ (unit_ne (o.left _ (mem_filter.mp hx').1))]⟩
  exact (card_le_card hm).trans card_image_le

include e

theorem stable_card : (X*Y).card=(powers (X*Y) h).card*h := by
  have hu := unit_mul o.left o.right
  have ht := fill_card hu e.pos
  unfold fill at ht
  rw [e.period.periodic.fill e.pos hu] at ht
  exact ht

theorem stable_bound : 7*(X*Y).card≤25*h := by
  have := card_le_card (fill_sub e.pos X)
  have := card_le_card (fill_sub e.pos Y)
  have := e.kneser
  have := o.short
  omega

theorem weight : (powers X h).card+(powers Y h).card≤(powers (X*Y) h).card+1 := by
  apply Nat.le_of_mul_le_mul_right _ e.pos
  rw [add_mul,add_mul,one_mul,←o.stable_card e]
  unfold powers
  rw [←fill_card o.left e.pos,←fill_card o.right e.pos]
  exact e.kneser

theorem small_index : (powers (X*Y) h).card≤3 := by
  by_contra! hc
  have := Nat.mul_le_mul_right h (show 4≤(powers (X*Y) h).card by omega)
  rw [←o.stable_card e] at this
  have := o.stable_bound e
  have := e.pos
  omega

theorem big_period : 8*n≤25*h := by
  by_contra! hd
  have h₁ : 2≤(powers X h).card := by
    by_contra! hc
    have := (powers_one (show (powers X h).card≤1 by omega)).card e.pos o.left
    have := o.count
    omega
  have h₂ : 2≤(powers Y h).card := by
    by_contra! hc
    have := (powers_one (show (powers Y h).card≤1 by omega)).card e.pos o.right
    have := o.flip.count
    omega
  have := o.weight e
  have := o.small_index e
  have := o.two_cover hd e.pos (by omega)
  omega

theorem split : InOrbit X h ∨ InOrbit Y h := by
  have := e.pos
  have h₁ := o.big_period e
  have h₂ := o.short
  have h₃ := o.total
  have h₄ : (powers (X*Y) h).card≤2 := by
    by_contra! hc
    have := Nat.mul_le_mul_right h (show 3≤(powers (X*Y) h).card by omega)
    rw [←o.stable_card e] at this
    omega
  have := o.weight e
  exact (show (powers X h).card≤1 ∨ (powers Y h).card≤1 by omega).imp powers_one powers_one

end Rich

end Directions.BandGap.Lift.Drop.Gram.Window
