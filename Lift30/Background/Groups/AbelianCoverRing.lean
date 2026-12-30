module

public import Lift30.Background.Results.JamisonStrictCover

/-!
# The group ring relation when the doubles coincide with the vertices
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
open MonoidAlgebra
variable (R : Type*) [CommRing R]
def markers (A : Finset G) := ∑ x∈A, of R G x

omit [DecidableEq G] in
theorem markers_invariant (h : IsFiniteSubgroup H) (hx : x∈H) :
    of R G x*markers R H=markers R H := by
  unfold markers
  rw [mul_sum]
  exact sum_nbij' (fun y => x*y) (fun y => x⁻¹*y)
    (fun _ hy => h.mul_mem hx hy) (fun _ hy => h.mul_mem (h.inv_mem hx) hy)
    (fun _ _ => inv_mul_cancel_left ..) (fun _ _ => mul_inv_cancel_left ..)
    (fun _ _ => (map_mul ..).symm)

theorem Hollow.row_ring (f : Hollow A) (g : G → R) :
    (∑ x∈A, ∑ y∈A, g (x*y))=2*(∑ z∈restricted A, g z)+
      (∑ x∈A, g (x*x))+(2*lost A:ℕ)*g 1 := by
  have hv (p : G × G) (hp : p∈A ×ˢ A) : p.1*p.2∈restricted A := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact f.group.mul_mem (f.sub h₁) (f.sub h₂)
  have ht (x) (hx : x∈A) : x*x∈restricted A := f.group.mul_mem (f.sub hx) (f.sub hx)
  have hh := sum_fiberwise_of_maps_to' (g:=fun p : G×G => p.1*p.2) hv g
  have hs := sum_fiberwise_of_maps_to' (g:=fun x => x*x) ht g
  simp only [sum_const,nsmul_eq_mul,ordered_pairs,sum_product] at hh
  simp only [sum_const,nsmul_eq_mul] at hs
  change (∑ x∈restricted A, (diag A x:R)*g x)=_ at hs
  have he (z) (hz : z∈restricted A) : (s A z:R)*g z=
      2*g z+(diag A z:R)*g z+(if z=1 then (2*lost A:ℕ)*g 1 else 0) := by
    by_cases hn : z=1
    · rw [hn,density,ite_eq_left f.group.one_mem,f.axis₁.central,ite_eq_left rfl]
      push_cast
      ring
    rw [f.off hz hn,ite_eq_right hn]
    push_cast
    ring
  rw [←hh,sum_congr rfl he,sum_add_distrib,sum_add_distrib,hs,←mul_sum,sum_ite_eq',
    ite_eq_left f.group.one_mem]

theorem Hollow.ring_eq (f : Hollow A) (hi : SqInj A) (hc : CubeInj A) :
    (markers R A)^2=2*markers R (restricted A)+markers R A+(2*lost A:ℕ) := by
  have hn : A.card%3=2 := by
    have h₀ : A.card%3≠0 := f.no_zero hi hc
    have h₁ : A.card%3≠1 := f.no_one hi hc
    omega
  have ht : Set.InjOn (fun x : G => x*x) (↑A) := hi.mono f.sub
  have he : A.image (fun x => x*x)=A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ hx => f.doubling hi hc hn hx) (card_image_of_injOn ht).ge
  have hs : (∑ x∈A, of R G (x*x))=markers R A := by
    rw [←sum_image ht,he]
    rfl
  have hh := f.row_ring (MonoidAlgebra R G) (of R G)
  rw [hs,map_one,mul_one] at hh
  refine Eq.trans ?_ hh
  unfold markers
  rw [sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_sum,map_mul]

theorem Hollow.ring_square (f : Hollow A) (hi : SqInj A) (hc : CubeInj A) :
    (2*markers R A-1)^2=8*markers R (restricted A)+(8*lost A+1:ℕ) := by
  have ht := f.ring_eq R hi hc
  rw [sub_sq,mul_pow,ht]
  push_cast
  ring

end Pressure.Cover

end Directions
