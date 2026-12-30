module

public import Lift30.Flows.Differential
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The algebraic constants of a finitely generated field

A basis of the relative algebraic closure stays linearly independent over the
rational function field on a transcendence basis. The latter has finite index.
-/

@[expose] public section

noncomputable section
namespace Lift30

open IntermediateField MvPolynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι κ : Type*} {x : ι → K}

/-- Simultaneously clear a finite list of denominators. -/
theorem clear_basis_denominators (hx : AlgebraicIndependent F x)
    (s : Finset κ) (g : κ → IntermediateField.adjoin F (Set.range x)) :
    ∃ b : K, b ≠ 0 ∧ ∃ p : κ → MvPolynomial ι F, ∀ j ∈ s,
      (aeval x) (p j) = b * (g j : K) := by
  let P := MvPolynomial ι F
  let Q := FractionRing P
  let e := hx.aevalEquivField
  let f : κ → Q := fun j => e.symm (g j)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors P) s f
  have hbn : (aeval x) (b : P) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _
      (algebraicIndependent_iff_injective_aeval.mp hx) b.property
  refine ⟨_, hbn, ?_⟩
  have hi : ∀ j ∈ s, ∃ p : P, aeval x p = aeval x (b : P) * (g j : K) := by
    intro j hj
    obtain ⟨p, hp⟩ := hb j hj
    refine ⟨p, ?_⟩
    rw [← hx.aevalEquivField_algebraMap_apply_coe,
        ← hx.aevalEquivField_algebraMap_apply_coe (b : P)]
    change algebraMap P Q p = (b : P) • f j at hp
    rw [Algebra.smul_def] at hp
    change (e (algebraMap P Q p) : K) =
      (e (algebraMap P Q (b : P)) : K) * (g j : K)
    rw [hp, map_mul, IntermediateField.coe_mul]
    simp only [f, e.apply_symm_apply]
  choose! p hp using hi
  exact ⟨p, hp⟩

/-- Linear independence in the algebraic constants survives adjoining the
variables of a transcendence basis. -/
theorem constants_independent (hx : AlgebraicIndependent F x)
    {v : κ → algebraicClosure F K} (hv : LinearIndependent F v) :
    LinearIndependent (IntermediateField.adjoin F (Set.range x))
      (fun j => (v j : K)) := by
  let A := algebraicClosure F K
  have hx' : AlgebraicIndependent A x := hx.extendScalars A
  rw [linearIndependent_iff']
  intro s g h j hj
  obtain ⟨b,hb,p,hp⟩ := clear_basis_denominators hx s g
  let W : MvPolynomial ι A :=
    ∑ i ∈ s, C (v i) * (MvPolynomial.map (algebraMap F A) (p i))
  have hW : W = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hx')
    rw [map_zero]
    calc
      aeval x W = b * ∑ i ∈ s, g i • (v i : K) := by
        rw [Finset.mul_sum]
        simp only [W, map_sum, map_mul, aeval_C, aeval_map_algebraMap]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hp i hi]
        change (v i : K) * (b * (g i : K)) = b * ((g i : K) * (v i : K))
        ring
      _ = 0 := by rw [h, mul_zero]
  have hzero : p j = 0 := by
    apply MvPolynomial.ext
    intro m
    change (p j).coeff m = 0
    apply (linearIndependent_iff'.mp hv s (fun i => (p i).coeff m) ?_ j hj)
    have he : W.coeff m = 0 := by rw [hW]; rfl
    simp only [W, coeff_sum, coeff_C_mul, coeff_map] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, mul_comm]
  have h1 := hp j hj
  rw [hzero, map_zero] at h1
  exact Subtype.ext ((mul_eq_zero.mp h1.symm).resolve_left hb)

/-- Algebraic constants of an essentially finite type field form a finite
extension of the ground field. -/
theorem constants_finiteDimensional (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Algebra.EssFiniteType F K] :
    FiniteDimensional F (algebraicClosure F K) := by
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' F K
  let L := IntermediateField.adjoin F (Set.range t)
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp F L K
  have : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Basis.ofVectorSpace F (algebraicClosure F K)
  have hfinite := (constants_independent ht.1 b.linearIndependent).finite
  exact Module.Finite.of_basis b

theorem constants_numberField (K : Type*) [Field K] [CharZero K]
    [Algebra.EssFiniteType ℚ K] : NumberField (algebraicClosure ℚ K) := by
  have := constants_finiteDimensional ℚ K
  exact NumberField.mk

end Lift30
