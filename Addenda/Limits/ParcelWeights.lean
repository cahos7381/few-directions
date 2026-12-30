module

public import Addenda.Limits.ParcelRegular

/-!
# Clearing the direction denominators in a complex projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}

def track (x y : ι → ℂ) (i : ι) : ℂ[X] := C (x i)*X-C (y i)
def packet (D : Finset ℂ) : ℂ[X] := ∏ d∈D, (X-C d)
def denom (S : Finset ι) (x : ι → ℂ) (i : ι) := ∏ j∈S.erase i, (x i - x j)
def weight (S : Finset ι) (x y : ι → ℂ) (i : ι) : ℂ[X] :=
  C (denom S x i)⁻¹ * packet (missing S x y i)
def gaps (S : Finset ι) (x y : ι → ℂ) (i : ι) : ℂ[X] :=
  ∏ j∈S.erase i, (track x y i - track x y j)

theorem collision (hx : x i ≠ x j) :
    (track x y i).eval t = (track x y j).eval t ↔ Gauge.slope x y i j=t := by
  rw [Gauge.slope_eq hx]
  simp only [track,eval_sub,eval_mul,eval_X,eval_C,along]
  constructor <;> intro h <;> linear_combination -h

theorem track_sub (hx : x i≠x j) :
    track x y i-track x y j=C (x i-x j)*(X-C (Gauge.slope x y i j)) := by
  have hh := along_slope (y:=y) hx
  unfold along at hh
  unfold track
  rw [mul_sub,← C_mul,mul_comm (x i-x j),← hh,map_sub,map_sub]
  ring

theorem node : (packet D).eval t=0 ↔ t∈D := by
  simp [packet,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem packet_degree (D : Finset ℂ) : (packet D).natDegree = D.card := by
  simp [packet,natDegree_prod_of_monic,monic_X_sub_C]

theorem packet_ne (D : Finset ℂ) : packet D≠0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem denom_ne (h : Set.InjOn x ↑S) (hi : i∈S) : denom S x i≠0 :=
  prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr fun e =>
    (mem_erase.mp hj).1 (h (mem_erase.mp hj).2 hi e.symm)

theorem Clean.weight_degree (h : Clean S x y) (hi : i∈S) :
    (weight S x y i).natDegree=slack S x y := by
  rw [weight,natDegree_C_mul (inv_ne_zero (denom_ne h.sep hi)),packet_degree,h.missing_card hi]

theorem Clean.top (h : Clean S x y) (hi : i∈S) :
    (weight S x y i).coeff (slack S x y)=(denom S x i)⁻¹ := by
  have hh : (packet (missing S x y i)).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [weight,coeff_C_mul,← h.missing_card hi,← packet_degree (missing S x y i),
    hh.coeff_natDegree,mul_one]

theorem Clean.product (h : Clean S x y) (hi : i∈S) :
    gaps S x y i=C (denom S x i)*packet (seen S x y i) := by
  rw [gaps,denom,map_prod,packet,seen,prod_image (h.unique hi),← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  exact track_sub (h.ne hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)

theorem Clean.fundamental (h : Clean S x y) (hi : i∈S) :
    weight S x y i * gaps S x y i=packet (dirs S x y) := by
  rw [weight,h.product hi,mul_mul_mul_comm,← C_mul,inv_mul_cancel₀ (denom_ne h.sep hi),
    map_one,one_mul,missing,packet,packet,packet,prod_sdiff (h.seen_sub hi)]

end Parcel

end Directions
