/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.GSValues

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

private def primary (q : ℝ) : ℚ⟮q⟯ →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (IsScalarTower.toAlgHom ℚ ℚ⟮q⟯ ℝ)

private theorem primary_norm (z : ℚ⟮q⟯) :
    ‖primary q z‖ = |algebraMap ℚ⟮q⟯ ℝ z| := by
  change ‖((algebraMap ℚ⟮q⟯ ℝ z : ℝ):ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs]

theorem degree_pos (hi : IsIntegral ℤ q) : 0 < (minpoly ℤ q).natDegree := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [←degree_eq hi]
  exact Fintype.card_pos_iff.mpr ⟨primary q⟩

theorem mass_positive (hi : IsIntegral ℤ q) : 0 < mass q := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [mass_eq hi]
  exact prod_pos (fun _ _ => zero_lt_one.trans_le (le_max_left ..))

/-- A Garsia separation inequality valid for real algebraic integers of
either sign. The left side removes the distinguished embedding from the
Mahler product on the right. No lower bound on n or H is needed. -/
theorem separation_max (hi : IsIntegral ℤ q) (hx : x∈digits H q n) (hy : y∈digits H q n)
    (hne : x≠y) :
    (max 1 |q|)^n ≤ |x-y| * ((n:ℝ)*H)^((minpoly ℤ q).natDegree-1) * mass q ^ n := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  let U := (univ : Finset (ℚ⟮q⟯ →ₐ[ℚ] ℂ)).erase (primary q)
  let f := fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => max 1 ‖σ (AdjoinSimple.gen ℚ q)‖
  have hu : U.card=(minpoly ℤ q).natDegree-1 := by
    rw [show U=univ.erase (primary q) from rfl,card_erase_of_mem (mem_univ _),card_univ,degree_eq hi]
  have hm : mass q=(max 1 |q|) * ∏ σ ∈ U, f σ := by
    rw [mass_eq hi,←mul_prod_erase _ f (mem_univ (primary q))]
    have hv : f (primary q)=max 1 |q| := by
      simp only [f,primary_norm,AdjoinSimple.algebraMap_gen]
    rw [hv]
  obtain ⟨z,hz,hi',hb⟩ := difference_lift hi hx hy
  have hz' : z≠0 := fun he => sub_ne_zero.mpr hne (hz.symm.trans (by rw [he,map_zero]))
  have hh := norm_lower hi' hz'
  rw [←mul_prod_erase _ (fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => ‖σ z‖) (mem_univ (primary q)),primary_norm,hz] at hh
  have hl : (∏ σ ∈ U, ‖σ z‖) ≤ ((n:ℝ)*H)^((minpoly ℤ q).natDegree-1) *
      (∏ σ ∈ U, f σ)^n := by
    have hl' : (∏ σ ∈ U, ‖σ z‖) ≤ ∏ σ ∈ U, ((n:ℝ)*H * (f σ)^n) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hb σ)
    rwa [prod_mul_distrib,prod_const,hu,prod_pow] at hl'
  have hu' := hh.trans (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  have hm' := mul_le_mul_of_nonneg_left hu'
    (pow_nonneg (zero_le_one.trans (le_max_left (1:ℝ) |q|)) n)
  rw [hm]
  convert hm' using 1 <;> ring

theorem diameter_max (hi : IsIntegral ℤ q) (hx : x∈digits H q n) (hy : y∈digits H q n) :
    |x-y| ≤ (n:ℝ)*H*(max 1 |q|)^n := by
  obtain ⟨z,hz,_,hb⟩ := difference_lift hi hx hy
  have hh := hb (primary q)
  rwa [primary_norm,hz,primary_norm,AdjoinSimple.algebraMap_gen] at hh

theorem separation (hq : 1 < q) (hi : IsIntegral ℤ q) (hx : x∈digits H q n)
    (hy : y∈digits H q n) (hne : x≠y) :
    q^n ≤ |x-y| * ((n:ℝ)*H)^((minpoly ℤ q).natDegree-1) * mass q ^ n := by
  have h := separation_max hi hx hy hne
  rwa [abs_of_pos (zero_lt_one.trans hq),max_eq_right hq.le] at h


end MeasureGrowth


end Directions.Critical
