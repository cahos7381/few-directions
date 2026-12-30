module

public import Lift30.Background.Groups.AbelianCoverParameters

/-!
# The two cyclic subgroups of a centered eight point cover
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
def radial (x : G) := (range 5).image fun i => x^i

theorem radial_self (x : G) : x∈radial x :=
  mem_image.mpr ⟨1,mem_range.mpr (by decide),pow_one _⟩

theorem radial_size (h : orderOf x=5) : (radial x).card=5 := by
  have hi : Set.InjOn (fun i : ℕ => x^i) (↑(range 5)) :=
    pow_injOn_Iio_orderOf.mono (fun _ hi => by rw [Set.mem_Iio,h];exact mem_range.mp hi)
  rw [radial,card_image_of_injOn hi,card_range]

theorem radial_group (h : orderOf x=5) : IsFiniteSubgroup (radial x) := by
  have he : x^5=1 := by rw [←h,pow_orderOf_eq_one]
  have hs (i : ℕ) : x^i∈radial x := by
    exact mem_image.mpr ⟨i%5,mem_range.mpr (Nat.mod_lt _ (by decide)),by
      simpa only [h] using pow_mod_orderOf x i⟩
  refine ⟨by simpa using hs 0,?_,?_⟩
  · intro u v hu hv
    obtain ⟨i,-,rfl⟩ := mem_image.mp hu
    obtain ⟨j,-,rfl⟩ := mem_image.mp hv
    rw [←pow_add]
    exact hs _
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have hi' := mem_range.mp hi
  have hv : x^i*x^(5-i)=1 := by rw [←pow_add,Nat.add_sub_of_le hi'.le,he]
  rw [inv_eq_of_mul_eq_one_right hv]
  exact hs _

theorem Hollow.radial (f : Hollow A) (hx : x∈A) :
    orderOf x=5 ∧ (radial x).erase 1⊆A := by
  obtain ⟨hi,hc⟩ := abelian_inj f.group f.index
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨orderOf_eq_prime (f.exponent hi hc (f.sub hx)) (fun h => f.missing (h ▸ hx)),?_⟩
  have ht : A.card%3=2 := by rw [f.parameters.1]
  have h₂ := f.doubling hi hc ht hx
  intro y hy
  obtain ⟨hn,hy⟩ := mem_erase.mp hy
  obtain ⟨i,hh,rfl⟩ := mem_image.mp hy
  have hl := mem_range.mp hh
  interval_cases i
  · exact (hn (pow_zero _)).elim
  · rwa [pow_one]
  · rw [sq];exact h₂
  · exact f.cube hx
  rw [show 4=2+2 by decide,pow_add,sq]
  exact f.doubling hi hc ht h₂

end Pressure.Cover

end Directions
