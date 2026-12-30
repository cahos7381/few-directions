/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTwist

/-!
# The lift cannot increase either direction count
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



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

theorem rel_count {R : ℂ → ℂ → Prop} (hex : ∀ x∈A, ∃ y∈B, R x y)
    (hi : ∀ x z y, R x y → R z y → x=z) : A.card≤B.card := by
  have hc (x : A) : ∃ y : B, R x.val y.val := by
    obtain ⟨y,hy,he⟩ := hex x.val x.property
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using hc
  refine card_le_card_of_injective (f:=f) ?_
  intro x z h
  have hu := hf x
  rw [h] at hu
  exact Subtype.ext (hi _ _ _ hu (hf z))

def signedLift (P : Finset ℂ) (ψ : ℂ → ℝ) (f : ℝ → ℂ) (a b : ℂ) : Prop :=
  ∃ x∈P, ∃ y∈P, (x*y=b ∨ x*y= -b) ∧ a=b*f (ψ x+ψ y)

namespace Twisting
variable (o : Twisting P ψ j f)
include o

theorem unique (u v b : ℂ) (ha : signedLift P ψ f u b) (hb : signedLift P ψ f v b) : u=v := by
  obtain ⟨x,hx,y,hy,e,rfl⟩ := ha
  obtain ⟨z,hz,w,hw,h,rfl⟩ := hb
  have hs := o.toShort.signed hx hy hz hw (by rcases e with e|e <;> rcases h with h|h <;> simp [e,h])
  rw [hs]

theorem from_products (ha : a∈products (lifted P ψ f)) :
    ∃ b∈products P, signedLift P ψ f a b := by
  obtain ⟨v,hv,w,hw,hn,rfl⟩ := (mem_products o.all_unit).mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  refine ⟨_,included o.unit hx hy (ne_of_apply_ne _ hn),_,hx,_,hy,.inl rfl,?_⟩
  rw [twist,twist,o.char.add]
  ring

theorem from_radial (ha : a∈radial (lifted P ψ f)) :
    ∃ b∈radial P, signedLift P ψ f a b := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  refine ⟨_,mem_image_of_mem _ hx,_,hx,_,hx,.inr (by simp [pow_two]),?_⟩
  rw [twist,o.char.add]
  ring

theorem counts : (codes (lifted P ψ f)).card≤(codes P).card := by
  rw [←prod_card,←prod_card]
  exact rel_count (fun _ => o.from_products) o.unique

theorem centre_counts :
    (codes (insert 0 (lifted P ψ f))).card≤(codes (insert 0 P)).card := by
  rw [←halo_count o.all_unit,←halo_count o.unit]
  apply rel_count _ o.unique
  intro a ha
  rcases mem_union.mp ha with e|e
  · obtain ⟨b,hb,h⟩ := o.from_products e
    exact ⟨b,mem_union_left _ hb,h⟩
  obtain ⟨b,hb,h⟩ := o.from_radial e
  exact ⟨b,mem_union_right _ hb,h⟩

theorem undo_three (ht : Triple (lifted P ψ f) h) (hm : (codes P).card≤2*P.card) :
    Triple P h := by
  have hh : 0<h := by have := ht.2.1;omega
  have hc : (powers P h).card≤(powers (lifted P ψ f) h).card := by
    apply rel_count (R:=fun u v => ∃ x∈P, x^h=u ∧ twist ψ f x^h=v)
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hx),_,hx,rfl,rfl⟩
    intro u v b he hf
    obtain ⟨x,hx,rfl,rfl⟩ := he
    obtain ⟨y,hy,rfl,e⟩ := hf
    exact o.powers_eq hh hx hy e.symm
  rw [ht.2.2.2.1] at hc
  have hn := o.size.symm.trans ht.2.2.1
  apply triple_of o.unit ht.2.1 hc hn
  have hi := o.counts
  rw [ht.count,o.size] at hi
  omega

end Twisting

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
