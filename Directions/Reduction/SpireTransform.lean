module

public import Directions.Reduction.SpireEntire

/-!
# The actual signed Vandermonde moment with two denominators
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

def projected (P A : Finset ℂ) (l : ℕ) (σ ψ : ℂ → ℂ) (t : ℂ) :
    Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => ∑ x ∈ A, σ x * (Vista.rays P).eval t /
    (jac P t x * jac A t x) * ψ (project t x) * (project t x)^(i.val+j.val)

theorem denom_eval (A : Finset ℂ) (z : ℂ) :
    denominator (slopeSet A) z = (Vista.rays A).eval z :=
  (Vista.rays_value A z).symm

theorem atom_eval (hp : Regular P) (hs : A ⊆ P) (hx : x ∈ A)
    (ht : t.im ≠ 0) (σ ψ : ℂ → ℂ) (k : ℕ) :
    (denominator (slopeSet A) t)⁻¹ * (σ x * powerTerm P A ψ t k x) =
      σ x * (Vista.rays P).eval t / (jac P t x * jac A t x) *
        ψ (project t x) * (project t x)^k := by
  rw [powerTerm,atom,weight_at hp (hs hx) ht,weight_at (subset_regular hp hs) hx ht,denom_eval]
  have hg := Vista.ray_ne A ht
  have hP := jac_ne ht P x
  have hA := jac_ne ht A x
  field_simp

theorem projected_eq (hp : Regular P) (hs : A ⊆ P) (ht : t.im ≠ 0)
    (l : ℕ) (σ ψ : ℂ → ℂ) :
    (denominator (slopeSet A) t)⁻¹ • principalPart P A l σ ψ t =
      projected P A l σ ψ t := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,principalPart,projected,Matrix.of_apply,Matrix.of_apply,
    node,mul_sum]
  exact sum_congr rfl (fun x hx => atom_eval hp hs hx ht σ ψ _)

theorem transform (hp : Regular P) (hs : A ⊆ P) (σ : ℂ → ℂ)
    (hψ : ∀ z, AnalyticAt ℂ ψ z) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
        (projected P A l σ ψ z + Z).det := by
  obtain ⟨G,hG,he⟩ := entire_num hp hs σ hψ Z
  refine ⟨G,hG,?_⟩
  intro z hz
  rw [he _ (nonreal hz _),projected_eq hp hs hz]

def external (W : ℂ[X]) (z : ℂ) : ℂ := Complex.exp (W.eval z)

theorem external_entire (W : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (external W) z :=
  (W.differentiable.analyticAt z).cexp

end Spire

end Directions
