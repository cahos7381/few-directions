/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGUpper
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

/-- Primitive integer associate of the rational minimal polynomial. Only
the absolute value of its leading coefficient is used. -/
def primitivePoly (q : ℂ) : ℤ[X] :=
  (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ q)).primPart

def denom (q : ℂ) : ℕ := (primitivePoly q).leadingCoeff.natAbs

def weightedMass (q : ℂ) : ℝ :=
  denom q * (((primitivePoly q).aroots ℂ).map (fun z => max (1:ℝ) ‖z‖)).prod

namespace Height

theorem primitive_nonzero (q : ℂ) : primitivePoly q ≠ 0 := primPart_ne_zero _

theorem denom_pos (q : ℂ) : 0 < denom q :=
  Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (primitive_nonzero q))

theorem root_identity (hq : IsAlgebraic ℚ q) :
    (primitivePoly q).aroots ℂ = (minpoly ℚ q).aroots ℂ := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ q)
  have hf : f≠0 := fun he => minpoly.ne_zero hq.isIntegral
    (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  have hh : f.aroots ℂ = (minpoly ℚ q).aroots ℂ :=
    IsFractionRing.aroots_integerNormalization _
  calc
    _ = (C f.content*f.primPart).aroots ℂ :=
      (aroots_C_mul _ (mt content_eq_zero_iff.mp hf)).symm
    _ = _ := by rw [←eq_C_content_mul_primPart];exact hh

theorem degree_eq (hq : IsAlgebraic ℚ q) :
    (primitivePoly q).natDegree=(minpoly ℚ q).natDegree := by
  have h := congrArg Multiset.card (root_identity hq)
  rw [aroots_def,aroots_def,←(IsAlgClosed.splits _).natDegree_eq_card_roots,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h
  exact h

theorem primitive_root (hq : IsAlgebraic ℚ q) : aeval q (primitivePoly q)=0 := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ q)
  have hf : f≠0 := fun he => minpoly.ne_zero hq.isIntegral
    (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  have hh : aeval q f = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ q)
  rw [eq_C_content_mul_primPart f,map_mul,aeval_C] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr (mt content_eq_zero_iff.mp hf))

theorem primitive_dvd (g : ℤ[X]) (hg : aeval q g = 0) : primitivePoly q ∣ g := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ q)
  have hp : (primitivePoly q).IsPrimitive := isPrimitive_primPart _
  apply (hp.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
  have hd : minpoly ℚ q ∣ g.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ q (by rwa [aeval_map_algebraMap])
  have hb : (primitivePoly q).map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ) :=
    Polynomial.map_dvd _ (primPart_dvd _)
  obtain ⟨b,hb',he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ q)
  have hu := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K:=ℚ) hb'
  rw [show f.map (algebraMap ℤ ℚ)=b • minpoly ℚ q from he,
    ←algebraMap_smul ℚ,smul_eq_C_mul] at hb
  exact hb.trans (((isUnit_iff_ne_zero.mpr hu).map C).mul_left_dvd.mpr hd)

theorem one_le_mass (q : ℂ) : 1 ≤ weightedMass q := by
  unfold weightedMass
  refine one_le_mul_of_one_le_of_one_le (by exact_mod_cast denom_pos q) ?_
  generalize (primitivePoly q).aroots ℂ = S
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_max_left ..) ih

end Height

end ComplexGap


end Directions.Critical
