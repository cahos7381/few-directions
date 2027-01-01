/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferPower
public import Toric31.Specialization.Transfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! One rational cyclic specialization for every finite affine feasibility test. -/

namespace ComplexGap

namespace Transfer

open MvPolynomial

variable {d m n : ℕ} {q : Fin d → ℂ} {b : ℂ}

theorem power_affine (hi : AlgebraicIndependent ℚ q)
    {I J : Type*} [Fintype I] [Fintype J]
    (a : J → I → MvPolynomial (Fin d) ℚ) (c : J → MvPolynomial (Fin d) ℚ) (u : J → Prop) :
    ∀ᶠ n in atTop,
      (∃ x : I → ℂ, ∀ j, (∑ i,power_map d n (a j i)*x i=power_map d n (c j)) ↔ u j) ↔
      (∃ x : I → ℂ, ∀ j, (∑ i,specialization q (a j i)*x i=specialization q (c j)) ↔ u j) :=
  transfer _ _ (power hi) a c u

theorem rational_coordinate (n : ℕ) (i : Fin d) :
    ∃ x : ℚ,0<x ∧ (x:ℂ)=power_map d n (X i) := by
  refine ⟨(2:ℚ)^(n*(n+1)^i.val),pow_pos (zero_lt_two' ℚ) _,?_⟩
  rw [power_map_X,Rat.cast_pow]
  simp

theorem rational_map (n : ℕ) (P : MvPolynomial (Fin d) ℚ) :
    ∃ x : ℚ,(x:ℂ)=power_map d n P := by
  let r : Fin d → ℚ := fun i => 2^(n*(n+1)^i.val)
  refine ⟨aeval r P,?_⟩
  change algebraMap ℚ ℂ (aeval r P) = aeval (power_point n) P
  rw [map_aeval,aeval_def]
  simp [r]
  rfl

end Transfer

end ComplexGap

end Directions.Critical
