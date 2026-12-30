module

public import Addenda.Angles.Ten28Split

/-!
# The normalized sextic of the squaring test
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


open Polynomial

structure Six where
  s₅ : ℂ
  s₄ : ℂ
  s₃ : ℂ
  s₂ : ℂ
  s₁ : ℂ
  s₀ : ℂ

namespace Six

variable (H : Six)

def P : Polynomial ℂ :=
  X^6 + (C H.s₅*X^5 + C H.s₄*X^4 + C H.s₃*X^3 + C H.s₂*X^2 + C H.s₁*X^1 + C H.s₀)

theorem monic : H.P.Monic := by
  unfold P
  apply monic_X_pow_add
  compute_degree!

theorem degree : H.P.natDegree ≤ 6 := by
  unfold P
  compute_degree!

def Good : Prop := IsIntegral ℤ H.s₅ ∧ IsIntegral ℤ H.s₄ ∧ IsIntegral ℤ H.s₂ ∧
    IsIntegral ℤ H.s₁ ∧ IsIntegral ℤ H.s₀

theorem saturated (hh : 0 < h) (hy : ∀ y ∈ Y, y^h = 1)
    (he : ∀ y ∈ Y, H.P.eval y = 0) (hs : 6 ≤ Y.card) : H.Good ∧ H.s₀^h = 1 := by
  obtain ⟨hp,hk⟩ := Ten28.split H.monic H.degree he hs
  have hc (i) : IsIntegral ℤ (H.P.coeff i) := hp ▸ integral_coeff hh hy i
  have ha : (H.P.coeff 0)^h = 1 := hp ▸ constant_root hy hk
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  have h₄ := hc 4
  have h₅ := hc 5
  norm_num [P,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X] at h₀ h₁ h₂ h₄ h₅ ha
  exact ⟨⟨h₅,h₄,h₂,h₁,h₀⟩,ha⟩

end Six

def test (a b c d e f : ℂ) : Six where
  s₅ := ((4*b-1)*d-a^2)/(4*a*d)
  s₄ := (4*a*e+4*c*d-2*a*b)/(4*a*d)
  s₃ := ((4*b-1)*e-b^2-2*a*c)/(4*a*d)
  s₂ := (4*c*e+4*a*f-2*b*c)/(4*a*d)
  s₁ := ((4*b-1)*f-c^2)/(4*a*d)
  s₀ := 4*c*f/(4*a*d)

end Directions.Ten28
