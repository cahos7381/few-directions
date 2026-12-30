/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveColumn

/-!
# A projective relation between the coefficients of the two monic quartics
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {F G : Form} {A b c C K : ℂ} {σ : ℂ ≃+* ℂ}

def normHead (F G : Form) := F.a^2*G.c-G.a*F.c^2
def det (F : Form) := F.a*F.d-F.b*F.c

structure Expansion (F G : Form) (A b c C K : ℂ) : Prop where
  lead : normHead F G≠0
  first : normHead F G*A= -2*(F.a*F.b*G.c-G.a*F.c*F.d)
  second : normHead F G*b=F.b^2*G.c-G.a*F.d^2
  third : normHead F G*c=F.a^2*G.d-G.b*F.c^2
  fourth : normHead F G*C= -2*(F.a*F.b*G.d-G.b*F.c*F.d)
  last : normHead F G*K=F.b^2*G.d-G.b*F.d^2

def Test (σ : ℂ ≃+* ℂ) (A b c C K : ℂ) : Prop :=
  (C^2-4*c*K)*σ (A*c-C)=(A^2-4*b)*σ (b*C-K*A)

namespace Expansion
variable (q : Expansion F G A b c C K)
include q

theorem wronskian_left :
    (normHead F G)^2*(A*c-C)=2*F.a*F.c*det F*det G := by
  obtain ⟨-,h₁,-,h₃,h₄,-⟩ := q
  unfold normHead at h₁ h₃ h₄ ⊢
  unfold det
  linear_combination (F.a^2*G.c-G.a*F.c^2)*c*h₁ -
    2*(F.a*F.b*G.c-G.a*F.c*F.d)*h₃-(F.a^2*G.c-G.a*F.c^2)*h₄

theorem wronskian_right :
    (normHead F G)^2*(b*C-K*A)=2*F.b*F.d*det F*det G := by
  obtain ⟨-,h₁,h₂,-,h₄,h₅⟩ := q
  unfold normHead at h₁ h₂ h₄ h₅ ⊢
  unfold det
  linear_combination (F.a^2*G.c-G.a*F.c^2)*(b*h₄-K*h₁) -
    2*(F.a*F.b*G.d-G.b*F.c*F.d)*h₂+2*(F.a*F.b*G.c-G.a*F.c*F.d)*h₅

theorem discriminant_left :
    (normHead F G)^2*(A^2-4*b)=4*G.a*G.c*(det F)^2 := by
  obtain ⟨-,h₁,h₂,-,-,-⟩ := q
  unfold normHead at h₁ h₂ ⊢
  unfold det
  linear_combination ((F.a^2*G.c-G.a*F.c^2)*A-2*(F.a*F.b*G.c-G.a*F.c*F.d))*h₁-
    4*(F.a^2*G.c-G.a*F.c^2)*h₂

theorem discriminant_right :
    (normHead F G)^2*(C^2-4*c*K)=4*G.b*G.d*(det F)^2 := by
  obtain ⟨-,-,-,h₃,h₄,h₅⟩ := q
  unfold normHead at h₃ h₄ h₅ ⊢
  unfold det
  linear_combination ((F.a^2*G.c-G.a*F.c^2)*C-2*(F.a*F.b*G.d-G.b*F.c*F.d))*h₄-
    4*(F.a^2*G.c-G.a*F.c^2)*K*h₃-4*(F.a^2*G.d-G.b*F.c^2)*h₅

theorem positive (x : ℂ) :
    (quartic F (G.scale 1 1)).eval x =
      normHead F G*(x^4-A*x^3+(b+c)*x^2-C*x+K) := by
  obtain ⟨-,h₁,h₂,h₃,h₄,h₅⟩ := q
  simp only [quartic,Form.scale,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow]
  unfold normHead at *
  linear_combination x^3*h₁-x^2*(h₂+h₃)+x*h₄-h₅

theorem negative (x : ℂ) :
    (quartic F (G.scale (-1) 1)).eval x =
      -normHead F G*(x^4-A*x^3+(b-c)*x^2+C*x-K) := by
  obtain ⟨-,h₁,h₂,h₃,h₄,h₅⟩ := q
  simp only [quartic,Form.scale,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow]
  unfold normHead at *
  linear_combination -x^3*h₁+x^2*(h₂-h₃)+x*h₄-h₅

end Expansion

theorem Expansion.test (q : Expansion F (shade σ F) A b c C K) : Test σ A b c C K := by
  let t := (normHead F (shade σ F))^2
  have ht : t≠0 := pow_ne_zero _ q.lead
  unfold Test
  apply mul_left_cancel₀ (mul_ne_zero ht ((map_ne_zero_iff _ σ.injective).mpr ht))
  rw [mul_mul_mul_comm t (σ t),mul_mul_mul_comm t (σ t),←map_mul,←map_mul]
  unfold t
  rw [q.discriminant_left,q.discriminant_right,q.wronskian_left,q.wronskian_right]
  simp only [shade,map_mul,map_ofNat]
  ring

end Panel
end Fu

end Directions.BandGap.Lift
