/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCPrincipal
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Equation

/-! A primitive equation over any coefficient domain with gcds.
The derivative is taken in the distinguished variable. -/

open Polynomial

theorem primitive_over (R K : Type) [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Algebra K ℂ] {u : ℂ} (hu : IsAlgebraic K u) :
    ∃ p : R[X], aeval u (p.map (algebraMap R K)) = 0 ∧
      aeval u (derivative (p.map (algebraMap R K))) ≠ 0 ∧
      ∀ g : R[X], aeval u (g.map (algebraMap R K)) = 0 → p∣g := by
  let f := minpoly K u
  let g := IsLocalization.integerNormalization (nonZeroDivisors R) f
  have hn : g≠0 := fun h => minpoly.ne_zero hu.isIntegral
    (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  have hp : f.Separable := (minpoly.irreducible hu.isIntegral).separable
  have hf : aeval u f=0 := minpoly.aeval K u
  have hc := IsFractionRing.injective R K
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) f
  have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K:=K) hb
  have h₁ : algebraMap R K g.content ≠ 0 :=
    (map_ne_zero_iff _ hc).mpr (mt content_eq_zero_iff.mp hn)
  have he' : C (algebraMap R K g.content) * g.primPart.map (algebraMap R K) =
      C (algebraMap R K b) * f := by
    rw [←map_C,←Polynomial.map_mul,←eq_C_content_mul_primPart,←smul_eq_C_mul,algebraMap_smul]
    exact he
  refine ⟨g.primPart,?_,?_,?_⟩
  · have h := congrArg (aeval u) he'
    rw [map_mul,map_mul,aeval_C,hf,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr h₁)
  · have h := congrArg (aeval u) (congrArg derivative he')
    rw [derivative_C_mul,derivative_C_mul,map_mul,map_mul,aeval_C,aeval_C] at h
    intro hzero
    rw [hzero,mul_zero] at h
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr hb')
      (hp.aeval_derivative_ne_zero hf) h.symm
  intro r hr
  have hv : g.primPart.map (algebraMap R K) ∣ C (algebraMap R K b)*f :=
    he' ▸ dvd_mul_left _ _
  have hd := (isUnit_iff_ne_zero.mpr hb').map C
  exact ((isPrimitive_primPart g).dvd_iff_fraction_map_dvd_fraction_map K).mpr
    ((hd.dvd_mul_left.mp hv).trans (minpoly.dvd K u hr))

end Equation

end ComplexGap

end Directions.Critical
