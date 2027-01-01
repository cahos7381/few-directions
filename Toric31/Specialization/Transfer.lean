/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferFinite
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Specialization of every finite affine system, including a list
of equations required to fail. -/

theorem transfer {R : Type*} [CommRing R] (φ : R →+* ℂ) (ψ : ℕ → R →+* ℂ)
    (h : ∀ x, ∀ᶠ n in atTop, ψ n x=0 ↔ φ x=0)
    {I J : Type*} [Fintype I] [Fintype J]
    (a : J → I → R) (b : J → R) (u : J → Prop) :
    ∀ᶠ n in atTop,
      (∃ x : I → ℂ, ∀ j, (∑ i, ψ n (a j i)*x i=ψ n (b j)) ↔ u j) ↔
      (∃ x : I → ℂ, ∀ j, (∑ i, φ (a j i)*x i=φ (b j)) ↔ u j) := by
  simpa only [soluble,residual,linear,sub_eq_zero] using along φ ψ h univ a b u

end Directions.Critical.ComplexGap.Transfer
