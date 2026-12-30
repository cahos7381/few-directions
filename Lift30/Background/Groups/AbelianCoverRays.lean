module

public import Lift30.Background.Groups.AbelianCoverCase

/-!
# Nonidentity elements and the six groups of order five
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
omit [DecidableEq G] in
theorem fifth_mem (h : IsFiniteSubgroup X) (hs : X.card=5) (hx : x∈X) : x^5=1 := by
  have hm : x∈h.subgroup := hx
  have ht := pow_card_eq_one' (x:=(⟨x,hm⟩ : h.subgroup))
  rw [subgroup_card,hs] at ht
  have hv := congrArg Subtype.val ht
  exact hv

theorem determines_line (h : IsFiniteSubgroup X) (hs : X.card=5)
    (hx : x∈X) (hne : x≠1) : radial x=X := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hv := radial_size (orderOf_eq_prime (fifth_mem h hs hx) hne)
  exact eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
    h.subgroup.pow_mem (show x∈h.subgroup from hx) i) (by rw [hv,hs])

structure FivePlane (H : Finset G) : Prop where
  group : IsFiniteSubgroup H
  size : H.card=25
  exponent : ∀ x∈H, x^5=1

def pencil (H : Finset G) := (H.erase 1).image radial

theorem in_pencil (h : IsFiniteSubgroup X) (hs : X.card=5) (ht : X⊆H) :
    X∈pencil H := by
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0<(X.erase 1).card by rw [card_erase_of_mem h.one_mem,hs];decide)
  obtain ⟨hn,ha⟩ := mem_erase.mp hx
  exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,ht ha⟩,determines_line h hs ha hn⟩

variable (f : FivePlane H)
include f

theorem FivePlane.member (hx : X∈pencil H) :
    IsFiniteSubgroup X ∧ X.card=5 ∧ X⊆H := by
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨hn,hm⟩ := mem_erase.mp hx₀
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have ho := orderOf_eq_prime (f.exponent x hm) hn
  exact ⟨radial_group ho,radial_size ho,image_subset_iff.mpr fun i _ =>
    f.group.subgroup.pow_mem (show x∈f.group.subgroup from hm) i⟩

theorem FivePlane.six : (pencil H).card=6 := by
  have hv (X) (hX : X∈pencil H) : ((H.erase 1).filter fun z => radial z=X).card=4 := by
    obtain ⟨hx,hs,ht⟩ := f.member hX
    have he : ((H.erase 1).filter fun z => radial z=X)=X.erase 1 := by
      ext x
      rw [mem_filter,mem_erase,mem_erase]
      constructor
      · rintro ⟨⟨hn,-⟩,rfl⟩
        exact ⟨hn,radial_self _⟩
      exact fun h => ⟨⟨h.1,ht h.2⟩,determines_line hx hs h.2 h.1⟩
    rw [he,card_erase_of_mem hx.one_mem,hs]
  have hh := card_eq_sum_card_fiberwise (s:=H.erase 1) (t:=pencil H) (f:=radial)
    (fun _ hx => mem_image_of_mem _ hx)
  rw [sum_congr rfl hv,sum_const,smul_eq_mul,card_erase_of_mem f.group.one_mem,f.size] at hh
  omega

end Pressure.Cover

end Directions
