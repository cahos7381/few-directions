/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricDenominator

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Algebraic scalars stay independent over a purely transcendental extension. -/

namespace ComplexGap

namespace Toric

open Label MvPolynomial

variable {d f : ℕ} {q : Fin d → ℂ} {ζ : ℂ} {ι : Type*} [Fintype ι]

theorem algebraic_polynomials {v : ι → ℂ} (hi : AlgebraicIndependent ℚ q)
    (ha : ∀ i, IsAlgebraic ℚ (v i)) (hv : LinearIndependent ℚ v)
    (g : ι → MvPolynomial (Fin d) ℚ) (he : ∑ i, aeval q (g i)*v i=0) :
    ∀ i, g i=0 := by
  let K := algebraicClosure ℚ ℂ
  let u : ι → K := fun i => ⟨v i,mem_algebraicClosure_iff.mpr (ha i)⟩
  let P : MvPolynomial (Fin d) K := ∑ i,C (u i)*MvPolynomial.map (algebraMap ℚ K) (g i)
  have hz : aeval q P=0 := by
    unfold P
    rw [map_sum,←he]
    apply sum_congr rfl
    intro i _
    rw [map_mul,aeval_C,mul_comm,evaluate_lift]
    rfl
  have hp : P=0 := hi.extendScalars K (show aeval q P=aeval q 0 by rw [hz,map_zero])
  intro i
  apply MvPolynomial.ext
  intro m
  have hc := congrArg (fun p : MvPolynomial (Fin d) K => p.coeff m) hp
  have h0 : (0 : MvPolynomial (Fin d) K).coeff m=0 := rfl
  simp only [P,coeff_sum,coeff_C_mul,coeff_map,h0] at hc
  have hm : ∑ j,(g j).coeff m • v j=0 := by
    have h := congrArg (algebraMap K ℂ) hc
    rw [map_sum,map_zero] at h
    rw [←h]
    apply sum_congr rfl
    intro j _
    rw [map_mul,Algebra.smul_def,mul_comm]
    rw [IsScalarTower.algebraMap_apply ℚ K ℂ]
    rfl
  exact Fintype.linearIndependent_iff.mp hv (fun j => (g j).coeff m) hm i

theorem algebraic_independent_over_field {v : ι → ℂ} (hi : AlgebraicIndependent ℚ q)
    (ha : ∀ i, IsAlgebraic ℚ (v i)) (hv : LinearIndependent ℚ v) :
    LinearIndependent (field q) v := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  obtain ⟨t,ht,g,hg⟩ := polynomial_denominator x
  have he : ∑ j,aeval q (g j)*v j=0 := by
    rw [←mul_zero t,←hx,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hg,mul_assoc]
    rfl
  have h0 := hg i
  rw [algebraic_polynomials hi ha hv g he i,map_zero] at h0
  apply Subtype.ext
  exact (mul_eq_zero.mp h0.symm).resolve_left ht

theorem phase_independent (hi : AlgebraicIndependent ℚ q) (hf : 0<f)
    (hζ : IsPrimitiveRoot ζ f) :
    LinearIndependent (field q) (fun i : Fin f.totient => ζ^i.val) := by
  have ha : IsAlgebraic ℚ ζ := (hζ.isIntegral hf).tower_top.isAlgebraic
  apply algebraic_independent_over_field (v:=fun i : Fin f.totient => ζ^i.val) hi (fun i => ha.pow i.val)
  have h := linearIndependent_pow (K:=ℚ) ζ
  rw [←Polynomial.cyclotomic_eq_minpoly_rat hζ hf,Polynomial.natDegree_cyclotomic] at h
  exact h

end Toric

end ComplexGap

end Directions.Critical
