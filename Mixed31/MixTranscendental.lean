/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open MvPolynomial

variable {d f : ℕ} {q : Fin d → ℂ} {ζ τ : ℂ} {ι : Type*} [Fintype ι]
variable {K : IntermediateField ℚ ℂ}

theorem fractional (x : IntermediateField.adjoin K (Set.range q)) :
    ∃ g h : MvPolynomial (Fin d) K, aeval q h≠0 ∧ aeval q g=aeval q h*(x:ℂ) := by
  obtain ⟨g,h,he⟩ := (IntermediateField.mem_adjoin_range_iff K q _).mp x.property
  by_cases hz : aeval q h=0
  · rw [hz,div_zero] at he
    exact ⟨0,1,by simp,by simp [he]⟩
  exact ⟨g,h,hz,by rw [he,mul_div_cancel₀ _ hz]⟩

theorem polynomial_denominator (x : ι → IntermediateField.adjoin K (Set.range q)) :
    ∃ t : ℂ,t≠0 ∧ ∃ g : ι → MvPolynomial (Fin d) K,
      ∀ i, aeval q (g i)=t*(x i:ℂ) := by
  choose r s hs he using fun i => fractional (x i)
  let t := ∏ i,aeval q (s i)
  refine ⟨t,prod_ne_zero_iff.mpr (fun i _ => hs i),
    fun i => (∏ j∈univ.erase i,s j)*r i, fun i => ?_⟩
  rw [map_mul,map_prod,he,←mul_assoc,mul_comm _ (aeval q (s i)),
    mul_prod_erase _ (fun i => aeval q (s i)) (mem_univ i)]

theorem evaluate_lift (q : Fin d → ℂ) (g : MvPolynomial (Fin d) K) :
    aeval q (MvPolynomial.map (algebraMap K (algebraicClosure K ℂ)) g)=aeval q g := by
  rw [aeval_def,aeval_def]
  simp only [eval₂_map,←IsScalarTower.algebraMap_eq]

theorem algebraic_polynomials {v : ι → ℂ} (hi : AlgebraicIndependent K q)
    (ha : ∀ i, IsAlgebraic K (v i)) (hv : LinearIndependent K v)
    (g : ι → MvPolynomial (Fin d) K) (he : ∑ i, aeval q (g i)*v i=0) :
    ∀ i, g i=0 := by
  let J := algebraicClosure K ℂ
  let u : ι → J := fun i => ⟨v i,mem_algebraicClosure_iff.mpr (ha i)⟩
  let P : MvPolynomial (Fin d) J := ∑ i,C (u i)*MvPolynomial.map (algebraMap K J) (g i)
  have hz : aeval q P=0 := by
    unfold P
    rw [map_sum,←he]
    apply sum_congr rfl
    intro i _
    rw [map_mul,aeval_C,mul_comm,evaluate_lift]
    rfl
  have hp : P=0 := hi.extendScalars J (show aeval q P=aeval q 0 by rw [hz,map_zero])
  intro i
  apply MvPolynomial.ext
  intro m
  have hc := congrArg (fun p : MvPolynomial (Fin d) J => p.coeff m) hp
  have h0 : (0 : MvPolynomial (Fin d) J).coeff m=0 := rfl
  simp only [P,coeff_sum,coeff_C_mul,coeff_map,h0] at hc
  have hm : ∑ j,(g j).coeff m • v j=0 := by
    have h := congrArg (algebraMap J ℂ) hc
    rw [map_sum,map_zero] at h
    rw [←h]
    apply sum_congr rfl
    intro j _
    rw [map_mul,Algebra.smul_def,mul_comm]
    rw [IsScalarTower.algebraMap_apply K J ℂ]
    rfl
  exact Fintype.linearIndependent_iff.mp hv (fun j => (g j).coeff m) hm i

theorem algebraic_independent_over_field {v : ι → ℂ} (hi : AlgebraicIndependent K q)
    (ha : ∀ i, IsAlgebraic K (v i)) (hv : LinearIndependent K v) :
    LinearIndependent (IntermediateField.adjoin K (Set.range q)) v := by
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


end Mixed

end ComplexGap


end Directions.Critical
