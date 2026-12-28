module

public import Directions.Occupancy.PolarSigns
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear transport of relations at roots of unity

Project the coefficients to the cyclotomic field by a linear retraction,
then use its conjugate embedding. No continuity of the retraction is required.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

open IntermediateField

variable {h e : ℕ}

theorem project (hh : 0 < h) (he : e.Coprime h) :
    ∃ σ : ℂ →+ ℂ, σ 1 = 1 ∧ ∀ x ∈ roots h, ∀ z : ℂ, σ (x*z) = x^e * σ z := by
  let : NeZero h := ⟨hh.ne'⟩
  let g := Apex.edge h
  have hg : IsPrimitiveRoot g h := Apex.edge_root hh
  let K := ℚ⟮g⟯
  have hi : IsIntegral ℚ g := (hg.isIntegral hh).tower_top
  have hr : g^e ∈ (minpoly ℚ g).aroots ℂ := by
    rw [←Polynomial.cyclotomic_eq_minpoly_rat hg hh,
      Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh,Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero (((hg.pow_of_coprime e he).isIntegral hh).tower_top),minpoly.aeval ..⟩
  let f : K →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hi).symm ⟨_,hr⟩
  have hf : f (AdjoinSimple.gen ℚ g) = g^e := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi _
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : ℂ) ≠ 0)
  let σ := f.toLinearMap.toAddMonoidHom.comp π.toAddMonoidHom
  refine ⟨σ,show f (π 1) = 1 by rw [hπ,map_one],?_⟩
  intro x hx z
  obtain ⟨i,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  have hs : g^i*z = (AdjoinSimple.gen ℚ g)^i • z := by
    rw [Algebra.smul_def,map_pow,AdjoinSimple.algebraMap_gen]
  change f (π _) = _ * f (π z)
  rw [hs,map_smul,smul_eq_mul,map_mul,map_pow,hf,pow_right_comm]

theorem transport {A B C : ℂ} (hh : 0 < h) (he : e.Coprime h) :
    ∃ a b c : ℂ, ∀ x ∈ roots h, ∀ y ∈ roots h,
      A + x*y*B = x + y*C → a + x^e*y^e*b = x^e + y^e*c := by
  obtain ⟨σ,h1,hm⟩ := project hh he
  refine ⟨σ A,σ B,σ C,?_⟩
  intro x hx y hy hxy
  have h := congrArg σ hxy
  have hx' : σ x = x^e := by simpa only [mul_one,h1] using hm x hx 1
  rw [map_add,map_add,hm _ (mul_mem_roots hh hx hy),mul_pow,hx',hm _ hy] at h
  exact h

end Mobius

end Directions
