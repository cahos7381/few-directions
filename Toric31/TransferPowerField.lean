/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferPowerFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Affine transfer with the specialized unknowns in any characteristic-zero field. -/

namespace ComplexGap

namespace Transfer

open MvPolynomial

variable {d m n : ℕ} {q : Fin d → ℂ} {b : ℂ}

def rational_map_at (d n : ℕ) : MvPolynomial (Fin d) ℚ →+* ℚ :=
  (aeval (fun i : Fin d => (2:ℚ)^(n*(n+1)^i.val))).toRingHom

def over (K : Type*) [Field K] [CharZero K] (d n : ℕ) : MvPolynomial (Fin d) ℚ →+* K :=
  (algebraMap ℚ K).comp (rational_map_at d n)

theorem over_X (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin d) :
    over K d n (X i)=(2:K)^(n*(n+1)^i.val) := by
  change algebraMap ℚ K (aeval (fun j : Fin d => (2:ℚ)^(n*(n+1)^j.val)) (X i)) = _
  rw [aeval_X,map_pow,map_ofNat]

theorem over_complex (n : ℕ) : over ℂ d n=power_map d n := by
  ext P
  · exact DFunLike.congr_fun (Subsingleton.elim _ _) _
  · rw [over_X,power_map_X]

theorem over_iff (K : Type*) [Field K] [CharZero K] (n : ℕ) (P : MvPolynomial (Fin d) ℚ) :
    over K d n P=0 ↔ power_map d n P=0 := by
  rw [←over_complex,over,over,RingHom.comp_apply,RingHom.comp_apply]
  simp

theorem power_over (K : Type*) [Field K] [CharZero K] (hi : AlgebraicIndependent ℚ q)
    (P : MvPolynomial (Fin d) ℚ) :
    ∀ᶠ n in atTop,over K d n P=0 ↔ specialization q P=0 :=
  (power hi P).mono fun n hn => (over_iff K n P).trans hn

theorem affine_over (K : Type*) [Field K] [CharZero K] (hi : AlgebraicIndependent ℚ q)
    {I J : Type*} [Fintype I] [Fintype J]
    (a : J → I → MvPolynomial (Fin d) ℚ) (c : J → MvPolynomial (Fin d) ℚ) (u : J → Prop) :
    ∀ᶠ n in atTop,
      (∃ x : I → K, ∀ j, (∑ i,over K d n (a j i)*x i=over K d n (c j)) ↔ u j) ↔
      (∃ x : I → ℂ, ∀ j, (∑ i,specialization q (a j i)*x i=specialization q (c j)) ↔ u j) := by
  have : _root_.Infinite K := _root_.Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simpa only [soluble,residual,linear,sub_eq_zero] using
    along (specialization q) (over K d) (power_over K hi) univ a c u

end Transfer

end ComplexGap

end Directions.Critical
