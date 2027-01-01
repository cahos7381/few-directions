/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassBasic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

open IntermediateField

/-- Evaluate any product over the embeddings of a simple number field by
taking a product over the complex roots of its generator. -/
theorem embeddings_product {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (pb : PowerBasis ℚ L) (f : ℂ → ℝ) :
    (∏ σ : L →ₐ[ℚ] ℂ, f (σ pb.gen)) =
      (((minpoly ℚ pb.gen).aroots ℂ).map f).prod := by
  let e : (L →ₐ[ℚ] ℂ) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots ℂ} := pb.liftEquiv'
  have hh : ((minpoly ℚ pb.gen).aroots ℂ).Nodup :=
    nodup_roots (.map (IsSeparable.of_integral ℚ _))
  rw [Fintype.prod_equiv e (fun σ => f (σ pb.gen)) (fun z => f z.val)
    (by intro σ; simp [e,PowerBasis.liftEquiv'_apply_coe])]
  rw [Finset.prod_mem_multiset _ _ f (fun _ => rfl),Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hh]

theorem mass_eq (hi : IsIntegral ℤ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    mass q = ∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, max 1 ‖σ (AdjoinSimple.gen ℚ q)‖ := by
  have hq : IsIntegral ℚ q := hi.tower_top
  have he := embeddings_product (adjoin.powerBasis hq) (fun z => max 1 ‖z‖)
  have eq : minpoly ℚ (AdjoinSimple.gen ℚ q) = minpoly ℚ q := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮q⟯ ℝ).injective,AdjoinSimple.algebraMap_gen]
  rw [adjoin.powerBasis_gen,eq,aroots_def,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    Polynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at he
  exact he.symm

theorem degree_eq (hi : IsIntegral ℤ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    Fintype.card (ℚ⟮q⟯ →ₐ[ℚ] ℂ) = (minpoly ℤ q).natDegree := by
  have hq : IsIntegral ℚ q := hi.tower_top
  rw [AlgHom.card,adjoin.finrank hq,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]

theorem norm_lower {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    {z : L} (hz : IsIntegral ℤ z) (hne : z≠0) :
    1 ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ z‖ := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hz)
  have hn : a≠0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (Algebra.norm_ne_zero_iff (R:=ℚ)).mpr hne ha.symm
  rw [←norm_prod,←Algebra.norm_eq_prod_embeddings,←ha,←IsScalarTower.algebraMap_apply ℤ ℚ ℂ,
    algebraMap_int_eq,Int.coe_castRingHom,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn


end MeasureGrowth


end Directions.Critical
