module

public import Directions.Margin.Mantle27TorusThirtyEight
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Kronecker's criterion from bounded coefficients
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

open IntermediateField
open scoped ComplexConjugate

namespace Dyadic

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- The bounded minimal polynomial proof of Kronecker's theorem, specialized
to a finite extension of the rationals. -/
theorem integral_unit_torsion {x : K} (hn : x ≠ 0) (hi : IsIntegral ℤ x)
    (hu : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let d := Module.finrank ℚ K
  let B := d.choose (d/2)
  have fin := bUnion_roots_finite (algebraMap ℤ K) d (Set.finite_Icc (-(B:ℤ)) (B:ℤ))
  have hw (n : ℕ) : x^n ∈ ⋃ f, ⋃ (_ : f.natDegree ≤ d ∧
      ∀ i, f.coeff i ∈ Set.Icc (-(B:ℤ)) (B:ℤ)),
      ((Polynomial.map (algebraMap ℤ K) f).roots.toFinset : Set K) := by
    let p := minpoly ℤ (x^n)
    have ht : IsIntegral ℤ (x^n) := hi.pow _
    have hp : p.Monic := minpoly.monic ht
    have hm : minpoly ℚ (x^n) = p.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ht
    have hd : p.natDegree ≤ d := by
      rw [← hp.natDegree_map (algebraMap ℤ ℚ),← hm]
      exact minpoly.natDegree_le _
    have hr (z) (hz : z ∈ (p.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ 1 := by
      have h' : z ∈ (minpoly ℚ (x^n)).rootSet ℂ := by
        rw [hm,Polynomial.rootSet]
        simp only [aroots,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
        exact Multiset.mem_toFinset.mpr hz
      obtain ⟨σ,rfl⟩ :=
        (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ (x^n)).symm.subset h'
      change ‖σ (x^n)‖ ≤ 1
      rw [map_pow,norm_pow,hu,one_pow]
    have hc (i : ℕ) : p.coeff i ∈ Set.Icc (-(B:ℤ)) (B:ℤ) := by
      have h := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) hp (IsAlgClosed.splits _) hd hr i
      rw [coeff_map] at h
      have h' : |(p.coeff i : ℤ)| ≤ (B:ℤ) := by
        change ‖(↑(p.coeff i) : ℂ)‖ ≤ _ at h
        rw [max_self,one_pow,one_mul,Complex.norm_intCast] at h
        exact_mod_cast h
      exact abs_le.mp h'
    apply Set.mem_iUnion.mpr
    refine ⟨p,Set.mem_iUnion.mpr ⟨⟨hd,hc⟩,Multiset.mem_toFinset.mpr ?_⟩⟩
    exact (Polynomial.mem_roots (hp.map (algebraMap ℤ K)).ne_zero).mpr
      (by rw [IsRoot,eval_map];exact minpoly.aeval ℤ (x^n))
  obtain ⟨a,_,b,_,hne,he⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo
    (f:=fun n : ℕ => x^n) Set.infinite_univ (fun n _ => hw n) fin
  have h (a b : ℕ) (hl : a < b) (he : x^a=x^b) :
      ∃ n : ℕ, 0 < n ∧ x^n=1 := by
    refine ⟨b-a,Nat.sub_pos_of_lt hl,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero a hn)
    rw [← pow_add,Nat.sub_add_cancel hl.le,one_mul,he]
  rcases hne.lt_or_gt with hl|hl
  · exact h a b hl he
  exact h b a hl he.symm

end Dyadic

end Directions.Biquad
