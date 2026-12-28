module

public import Directions.Margin.Mantle27TorusConjugate

/-!
# Two different sign coincidences give a monic relation on the phase
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic
variable {h : ℕ} {x z a y t : ℂ}

theorem integral_phase (hh : 0 < h) (ha : a^h=1)
    (he : x^4-2*a*x^3+2*x^2-2*a⁻¹*x+1=0) : IsIntegral ℤ x := by
  have ha' : IsIntegral ℤ a := IsIntegral.of_pow hh (by rw [ha];exact isIntegral_one)
  have hb' : IsIntegral ℤ a⁻¹ := IsIntegral.of_pow hh (by rw [inv_pow,ha,inv_one];exact isIntegral_one)
  let O := integralClosure ℤ ℂ
  let A : O := ⟨a,ha'⟩
  let B : O := ⟨a⁻¹,hb'⟩
  let p := -C (2*A)*X^3 + C 2*X^2 - C (2*B)*X + 1
  apply isIntegral_trans (A:=O)
  have hp : p.degree < (↑(4:ℕ)) := by
    have hd : p.natDegree ≤ 3 := by unfold p;compute_degree
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 4 by omega))
  refine ⟨X^4+p,monic_X_pow_add hp,?_⟩
  have h₁ : algebraMap O ℂ A = a := rfl
  have h₂ : algebraMap O ℂ B = a⁻¹ := rfl
  simp only [p,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_neg,eval₂_C,eval₂_sub,
    eval₂_one,eval₂_ofNat,map_mul,map_ofNat,h₁,h₂]
  linear_combination he

theorem Quad.simultaneous {Q : Quad}
    (hx : x ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (h₁ : Q.Holds x y) (h₂ : Q.Holds (-x) (-y))
    (h₃ : Q.Holds z t) (h₄ : Q.Holds z (-t)) :
    x^4-2*(z/x)*x^3+2*x^2-2*(z/x)⁻¹*x+1=0 := by
  have hv := Q.axis_unit ht h₃ h₄
  have he : P x * P (-x) = -2*P z := by
    unfold Holds at h₁ h₂
    have hl : Q.poly.eval y-Q.poly.eval (-y)=2*Q.e*y := by rw [Q.poly_eval,Q.poly_eval];ring
    have hu : P x + P (-x) = -4 := by simp only [P,inv_neg];ring
    apply mul_right_cancel₀ hy
    linear_combination
      P z*P (-x)*h₁/2 - P z*P x*h₂/2 - P z*P x*P (-x)*hl/2
      - P x*P (-x)*y*hv + P z*y*hu/2
  unfold P at he
  field_simp at he ⊢
  linear_combination -he

end Dyadic

end Directions.Biquad
