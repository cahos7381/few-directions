module

public import Directions.NearMinimum.RateRowsWang

/-!
# Contracting every rotation orbit to a single point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}

def powerSet (X : Finset G) (g : ℕ) := X.image (· ^ g)

structure Ringed (X H : Finset G) : Prop where
  group : IsFiniteSubgroup H
  acts : ∀ u∈H, ∀ x∈X, u*x∈X
  roots : ∀ u, u∈H ↔ u^H.card=1

theorem roots_group {F : Finset ℂˣ} (h : IsFiniteSubgroup F) (u : ℂˣ) :
    u∈F ↔ u^F.card=1 := by
  rw [←mem_coords,h.coords_eq_roots,mem_roots (card_pos.mpr h.nonempty)]
  exact ⟨fun he => Units.ext (by simpa using he),
    fun he => by simpa using congrArg Units.val he⟩

theorem power_units {X : Finset ℂˣ} (hu : ∀ x∈coords X, ‖x‖=1) (g : ℕ) :
    ∀ x∈coords (powerSet X g), ‖x‖=1 := by
  intro x hx
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu'
  simp [norm_pow,hu _ (mem_coords.mpr hy)]

theorem shift_mem : y∈translate x X ↔ y/x∈X := by
  rw [mem_translate_inv,div_eq_mul_inv,mul_comm]

namespace Ringed
variable (o : Ringed X H)
include o

omit [DecidableEq G] in
theorem same_power : x^H.card=y^H.card ↔ x/y∈H := by
  rw [o.roots,div_pow,div_eq_one]

omit [DecidableEq G] in
theorem translates (hx : x∈X) (he : y^H.card=x^H.card) : y∈X := by
  have ht := o.acts _ (o.same_power.mp he) _ hx
  rwa [div_mul_cancel] at ht

theorem fiber (hx : x∈X) :
    X.filter (fun y => y^H.card=x^H.card) = translate x H := by
  ext y
  rw [mem_filter,shift_mem,←o.same_power]
  exact ⟨And.right,fun h => ⟨o.translates hx h,h⟩⟩

theorem cardinal : X.card=(powerSet X H.card).card*H.card := by
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=powerSet X H.card) (f:=(· ^ H.card))
        (fun _ h => mem_image_of_mem _ h)]
  apply sum_const_nat
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  rw [o.fiber hy,card_translate]

theorem prod_set : Ringed (X*X) H := by
  refine ⟨o.group,?_,o.roots⟩
  intro u hu a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ha
  rw [←mul_assoc]
  exact mul_mem_mul (o.acts u hu x hx) hy

omit o in
theorem power_mul : powerSet (X*X) g=powerSet X g * powerSet X g := by
  ext z
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ht
    rw [mul_pow]
    exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,mul_mem_mul hx hy,mul_pow ..⟩

theorem full_count : (X*X).card=(powerSet X H.card * powerSet X H.card).card*H.card := by
  rw [←power_mul];exact o.prod_set.cardinal

end Ringed

end CompleteViews.Rates

end Directions
