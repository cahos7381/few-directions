module

public import Directions.Reduction.BearingCubic
public import Directions.Reduction.JamisonRayDerivative

/-!
# The signed symbol and its corrected holomorphic determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

open Mantle Spire

def signed (P D A : Finset ℂ) (σ ψ : ℂ → ℂ) (v x : ℂ) :=
  σ x * factor P v / (jac D v x * jac A v x) * fieldWeight P ψ (project v x)

def signedField (ν ρ Λ : Measure ℂ) (F : ℂ → ℝ) (v x : ℂ) :=
  potential Λ v - (U ν v x + U ρ v x) + F (project v x)

variable {D : Finset ℂ}

theorem signed_ne (hv : v.im≠0) (hs : ‖σ x‖=1) :
    signed P D A σ ψ v x ≠ 0 := by
  have hx : σ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hs];exact one_ne_zero)
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hx (factor_ne hv P))
    (mul_ne_zero (jac_ne hv _ _) (jac_ne hv _ _))) (Complex.exp_ne_zero _)

theorem signed_matrix (hp : Regular P) (l : ℕ) (v : ℂ) (D A : Finset ℂ) (σ ψ : ℂ → ℂ) :
    hankelOn A v (signed P D A σ ψ v) l =
      maskedMoment P D A l σ (fun z => constant P * fieldWeight P ψ z) v := by
  ext i j
  rw [hankelOn,maskedMoment,Matrix.of_apply,Matrix.of_apply]
  apply sum_congr rfl
  intro x _
  rw [signed,factor_polynomial hp]
  ring

theorem signed_transform (hp : Regular P) (hd : D ⊆ P) (ha : A ⊆ D)
    (hf : DifferentiableOn ℂ ψ (Metric.ball 0 R₀))
    (hs : B*T+B < R₀) (hb : ∀ x∈A, ‖x‖≤B) (σ : ℂ → ℂ)
    (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t : ℂ, ‖t‖ ≤ T → AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = Spire.correction (slopeSet A) (fun d => (links A σ d).card) z *
        (hankelOn A z (signed P D A σ ψ z) l + Z).det := by
  obtain ⟨G,hG,he⟩ := deleted_transform hp hd ha σ
    (fun z => constant P * fieldWeight P ψ z) Z
  refine ⟨G,?_,?_⟩
  · intro t ht
    exact hG t (fun x hx => analyticAt_const.mul
      (fieldWeight_analytic hf P (project_disk hs (hb _ hx) ht)))
  · intro t ht
    rw [signed_matrix hp]
    exact he _ ht

theorem log_signed (hv : v.im≠0) (hs : ‖σ x‖=1) (hn : (0:ℝ)<P.card) :
    logWeight P (signed P D A σ ψ v) x =
      Real.log ‖factor P v‖ / P.card -
        (logWeight P (jac D v) x + logWeight P (jac A v) x) + (ψ (project v x)).re := by
  have hD := norm_ne_zero_iff.mpr (jac_ne hv D x)
  have hA := norm_ne_zero_iff.mpr (jac_ne hv A x)
  have hP := norm_ne_zero_iff.mpr (factor_ne hv P)
  unfold logWeight
  rw [signed,norm_mul,norm_div,norm_mul,norm_mul,hs,one_mul,fieldWeight,Complex.norm_exp,
    Real.log_mul (div_ne_zero hP (mul_ne_zero hD hA)) (Real.exp_pos _).ne',
    Real.log_div hP (mul_ne_zero hD hA),Real.log_mul hD hA,Real.log_exp,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  field_simp

end Bearing

end Directions
