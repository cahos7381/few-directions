module

public import Directions.Reduction.SpireDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Global removal of every slope pole with an arbitrary constant perturbation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spire

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P A : Finset ℂ} {x y t z : ℂ} {d : ℝ} {l k : ℕ} {σ ψ : ℂ → ℂ}

def numerator (P A : Finset ℂ) (σ ψ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) (t : ℂ) :=
  principalPart P A l σ ψ t + denominator (slopeSet A) t • Z

theorem analytic_plug (F : ℝ[X]) (t : ℂ) : AnalyticAt ℂ (fun w => plug w F) t := by
  have he (w : ℂ) : plug w F = (F.map ofRealHom).eval w := by
    rw [eval_map];rfl
  simp only [he]
  exact (F.map ofRealHom).differentiable.analyticAt _

theorem analytic_project (x t : ℂ) : AnalyticAt ℂ (fun w => project w x) t := by
  simp only [← track_at]
  exact analytic_plug _ _

theorem analytic_term (P A : Finset ℂ) (hψ : ∀ z, AnalyticAt ℂ ψ z)
    (x t : ℂ) (k : ℕ) : AnalyticAt ℂ (fun w => powerTerm P A ψ w k x) t := by
  have hx := analytic_project x t
  exact (((analytic_plug (Jet.weight P x) t).mul
    (analytic_plug (Jet.weight A x) t)).mul ((hψ (project t x)).comp (f:=fun w => project w x) hx)).mul (hx.pow k)

theorem analytic_num (P A : Finset ℂ) (σ : ℂ → ℂ) (hψ : ∀ z, AnalyticAt ℂ ψ z)
    (Z : Matrix (Fin l) (Fin l) ℂ) (t : ℂ) : hol (numerator P A σ ψ Z) t := by
  intro i j
  simp only [numerator,principalPart,Matrix.add_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,node]
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro x _
    exact analyticAt_const.mul (analytic_term P A hψ x t _)
  exact (analytic_denom _ _).mul analyticAt_const

theorem num_rank (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A)
    (σ ψ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    (numerator P A σ ψ Z d).rank ≤ (links A σ d).card := by
  rw [numerator,denom_at hd,sub_self,zero_mul,zero_smul,add_zero]
  exact charge hp hs hd σ ψ l

theorem entire_num (hp : Regular P) (hs : A ⊆ P) (σ : ℂ → ℂ)
    (hψ : ∀ z, AnalyticAt ℂ ψ z) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧ ∀ z, away (slopeSet A) z →
      G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
        ((denominator (slopeSet A) z)⁻¹ • principalPart P A l σ ψ z + Z).det := by
  obtain ⟨G,hG,he⟩ := entire_quotient (r:=fun d => (links A σ d).card)
    (analytic_num P A σ hψ Z) (fun _ hd => num_rank hp hs hd σ ψ Z)
  refine ⟨G,hG,?_⟩
  intro z hz
  rw [he z hz,numerator,smul_add,inv_smul_smul₀ (denom_ne hz)]

end Spire

end Directions
