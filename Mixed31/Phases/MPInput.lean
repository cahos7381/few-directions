/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNScore

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Averaging over finite families of bases permuted by scalar twists.
There is no independence requirement between different bases. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

def Phase (v : ι → Fin r → ℂ) (τ : ℂ) : Prop :=
  τ≠0 ∧ ∃ e : Equiv.Perm ι, ∀ i j, τ*v i j=v (e i) j

structure PhaseFrame (B : Finset (Grid (d+1))) (K : IntermediateField ℚ ℂ)
    (u : ℂ) (q : Fin d → ℂ) (v : ι → Fin r → ℂ) (A : Finset ℂ) (C L e : ℕ) where
  independent : AlgebraicIndependent K q
  vectors : ∀ i, LinearIndependent (IntermediateField.adjoin K (Set.range q)) (v i)
  step : ∀ i j, Step A (C*e) (v i j)
  cheap : ∀ i, ∃ τ, Phase v τ ∧ Action A (L*e) (τ * factors u q i)
  target : Finset ℂ
  bound : target.card ≤ A.card+e
  offset : B → ℂ
  twist : B → ℂ
  stable : ∀ i : B, Phase v (twist i)
  into : ∀ i : B, A.image (fun x => (twist i*mono (factors u q) i.val)*x+offset i) ⊆ target

end Directions.Critical.ComplexGap.Mixed.Neigh
