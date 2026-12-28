module

public import Directions.Conic.JetOdd

/-!
# Projection moments below the strict three-halves threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem scale_weight (hp : Regular P) (hx : x∈P) :
    (weight P x).coeff (deficit P)=(scale P x)⁻¹ := by
  have hh : (packet (holes P x)).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [weight,coeff_C_mul,←holes_card hp hx,←packet_degree (holes P x),hh.coeff_natDegree,mul_one]

theorem moment_coeff (hp : Regular P) (k r : ℕ) :
    (moment P k r).coeff (r*1+k*deficit P)=
      ∑ x∈P,x.re^r*((scale P x)⁻¹)^k := by
  unfold moment
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro x hx
  have ht : ((track x)^r).natDegree≤r*1 := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left r (track_deg x)
  have hw : ((weight P x)^k).natDegree≤k*deficit P := by
    rw [natDegree_pow,weight_degree hp hx]
  rw [coeff_mul_add_eq_of_natDegree_le ht hw,
    coeff_pow_of_natDegree_le (track_deg x),coeff_pow_of_natDegree_le (weight_degree hp hx).le,
    scale_weight hp hx]
  simp [track]

theorem inverse_moment (hp : Regular P) (hk : Odd k)
    (hr : r+deficit P*k < (slopeSet P).card) :
    ∑ x∈P,x.re^r*((scale P x)⁻¹)^k=0 := by
  rw [←moment_coeff hp k r,odd_identity hp hk hr,coeff_zero]

theorem inverse_cube (hp : Regular P) (h : 2*(lines P).card+3<3*P.card) :
    ∑ x∈P,((scale P x)⁻¹)^3=0 := by
  have hc := count hp (by omega)
  rw [← Turn.slope_count hp] at h
  simpa using inverse_moment (r:=0) hp (by decide : Odd 3) (by omega)

end Jet

end Directions
