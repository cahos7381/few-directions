/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandLift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

/-- The second tuple obeys all the rational polynomial relations of the first. -/
def Specializes (q : Fin d → ℂ) (u : ℂ) (w : Fin d → ℂ) (z : ℂ) : Prop :=
  ∀ f : MvPolynomial (Option (Fin d)) ℚ,
    MvPolynomial.aeval (fun i => i.elim u q) f = 0 →
    MvPolynomial.aeval (fun i => i.elim z w) f = 0

/-- A uniformly expanding lift over an open subset of the unit torus. -/
def ExpansionOn (q : Fin d → ℂ) (u : ℂ) : Prop :=
  ∃ ω : Fin d → ℂ, (∀ i, ‖ω i‖ = 1) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → (∀ i, ‖w i-ω i‖ < δ) →
      ∃ z : ℂ, 1+δ ≤ ‖z‖ ∧ Specializes q u w z

/-- A local branch parametrized by one radial variable and independent phases. -/
def PowerBranch (q : Fin d → ℂ) (u : ℂ) (a : ℤ) (b : Fin d → ℤ) (η : ℂ) : Prop :=
  ∃ ω : Fin d → ℂ, (∀ i, ‖ω i‖ = 1) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → (∀ i, ‖w i-ω i‖ < δ) →
      ∃ t : ℂ, 1+δ ≤ ‖t‖ ∧ Specializes q u (fun i => w i*t^(b i)) (η*t^a)

theorem ExpansionOn.powerBranch {u : ℂ} (h : ExpansionOn q u) :
    PowerBranch q u 1 (fun _ => 0) 1 := by
  simpa [ExpansionOn, PowerBranch] using h

end ComplexGap


end Directions.Critical
