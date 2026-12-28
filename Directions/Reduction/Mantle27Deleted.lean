module

public import Directions.Reduction.Mantle27Spire

/-!
# Deleting inactive labels from the first denominator
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Wiring Jet Polynomial Plex Spire
open scoped Matrix ComplexConjugate

variable {P D A : Finset ℂ} {x t : ℂ} {d : ℝ} {l : ℕ} {ψ : ℂ → ℂ}

/-- The direction polynomial uses all of P, even for a proper retained set D. -/
def maskedMoment (P D A : Finset ℂ) (l : ℕ) (σ ψ : ℂ → ℂ) (t : ℂ) :
    Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => ∑ x ∈ A, σ x * (Vista.rays P).eval t /
    (jac D t x * jac A t x) * ψ (project t x) * (project t x)^(i.val+j.val)

def missingRays (P D : Finset ℂ) := denominator (slopeSet P \ slopeSet D)

theorem missingRays_mul (hd : D ⊆ P) (t : ℂ) :
    missingRays P D t * (Vista.rays D).eval t = (Vista.rays P).eval t := by
  rw [← denom_eval,← denom_eval]
  have h : slopeSet D ⊆ slopeSet P := Finset.image_mono chart (codes_mono hd)
  exact Finset.prod_sdiff h

theorem coupled_missing (hd : D ⊆ P) (A : Finset ℂ) (l : ℕ) (σ ψ : ℂ → ℂ) (t : ℂ) :
    coupled D A l σ (fun z a => missingRays P D z * ψ a) t = maskedMoment P D A l σ ψ t := by
  ext i j
  rw [coupled,projected,maskedMoment,Matrix.of_apply,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [← missingRays_mul hd]
  ring

/-- The order of correction only counts links inside A, independently of which
labels of P outside A are retained in D. -/
theorem deleted_transform (hp : Regular P) (hd : D ⊆ P) (ha : A ⊆ D)
    (σ ψ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t, (∀ x ∈ A, AnalyticAt ℂ ψ (project t x)) →
        AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
        (maskedMoment P D A l σ ψ z + Z).det := by
  obtain ⟨G,hG,he⟩ := coupled_transform (Spire.subset_regular hp hd) ha σ
    (fun z a => missingRays P D z * ψ a) Z
  refine ⟨G,?_,?_⟩
  · intro t ht
    exact hG t (fun x hx => (analytic_denom _ t).mul
      ((ht x hx).comp (f := fun z => project z x) (analytic_project x t)))
  · intro z hz
    rw [he z hz,coupled_missing hd]

theorem retained_all (P A : Finset ℂ) (l : ℕ) (σ ψ : ℂ → ℂ) (t : ℂ) :
    maskedMoment P P A l σ ψ t = projected P A l σ ψ t := rfl

end Directions.Mantle
