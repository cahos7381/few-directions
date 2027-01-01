/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandBranch
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A principal equation that controls all specializations and has
minimal monomial support. -/

structure Principal {d : ℕ} (q : Fin d → ℂ) (u : ℂ)
    (P : MvPolynomial (Option (Fin d)) ℚ) : Prop where
  root : MvPolynomial.aeval (fun i : Option (Fin d) => i.elim u q) P = 0
  simple : MvPolynomial.aeval (fun i : Option (Fin d) => i.elim u q)
    (MvPolynomial.pderiv none P) ≠ 0
  specialize : ∀ (w : Fin d → ℂ) (z : ℂ),
    MvPolynomial.aeval (fun i : Option (Fin d) => i.elim z w) P = 0 → Specializes q u w z
  minimal : ∀ Q : MvPolynomial (Option (Fin d)) ℚ, Q.support ⊂ P.support →
    MvPolynomial.aeval (fun i : Option (Fin d) => i.elim u q) Q = 0 → Q=0

end ComplexGap

end Directions.Critical
