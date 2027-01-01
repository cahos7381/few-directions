/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGField

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

private def primary (q : ℂ) : ℚ⟮q⟯ →ₐ[ℚ] ℂ :=
  IsScalarTower.toAlgHom ℚ ℚ⟮q⟯ ℂ

private def mirror (q : ℂ) : ℚ⟮q⟯ →ₐ[ℚ] ℂ :=
  (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (primary q)

private theorem distinct (hn : conj q ≠ q) : mirror q ≠ primary q := by
  intro h
  exact hn (DFunLike.congr_fun h (AdjoinSimple.gen ℚ q))

private theorem primary_eval (z : ℚ⟮q⟯) : primary q z = algebraMap ℚ⟮q⟯ ℂ z := rfl

private theorem mirror_norm (z : ℚ⟮q⟯) : ‖mirror q z‖ = ‖primary q z‖ :=
  Complex.norm_conj _

theorem degree_two (hi : IsIntegral ℤ q) (hn : conj q ≠ q) : 2 ≤ (minpoly ℤ q).natDegree := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [←degree_eq hi]
  exact Fintype.one_lt_card_iff.mpr ⟨_,_,distinct hn⟩

theorem mass_positive (hi : IsIntegral ℤ q) : 0 < mass q := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [mass_eq hi]
  exact prod_pos (fun _ _ => zero_lt_one.trans_le (le_max_left ..))

/-- The two conjugate embeddings both contribute the actual displacement
in the physical plane. Remove both from the remaining norm estimate. -/
theorem separation_pair (hi : IsIntegral ℤ q) (hn : conj q ≠ q)
    (hx : x∈digits H q n) (hy : y∈digits H q n) (hne : x≠y) :
    ((max 1 ‖q‖)^n)^2 ≤ ‖x-y‖^2 * ((n:ℝ)*H)^((minpoly ℤ q).natDegree-2) * mass q ^ n := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  let U := ((univ : Finset (ℚ⟮q⟯ →ₐ[ℚ] ℂ)).erase (primary q)).erase (mirror q)
  let f := fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => max 1 ‖σ (AdjoinSimple.gen ℚ q)‖
  have hmem : mirror q ∈ univ.erase (primary q) := mem_erase.mpr ⟨distinct hn,mem_univ _⟩
  have hu : U.card=(minpoly ℤ q).natDegree-2 := by
    unfold U
    rw [card_erase_of_mem hmem,card_erase_of_mem (mem_univ _),card_univ,degree_eq hi]
    omega
  have hm : mass q=(max 1 ‖q‖)^2 * ∏ σ ∈ U, f σ := by
    rw [mass_eq hi,←mul_prod_erase _ f (mem_univ (primary q)),←mul_prod_erase _ f hmem]
    have hv : f (primary q)=max 1 ‖q‖ := by
      simp only [f,primary_eval,AdjoinSimple.algebraMap_gen]
    have hw : f (mirror q)=f (primary q) := by simp only [f,mirror_norm]
    rw [hw,hv,←mul_assoc,←sq]
  obtain ⟨z,hz,hi',hb⟩ := difference_lift hi hx hy
  have hz' : z≠0 := fun he => sub_ne_zero.mpr hne (hz.symm.trans (by rw [he,map_zero]))
  have hh := MeasureGrowth.norm_lower hi' hz'
  rw [←mul_prod_erase _ (fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => ‖σ z‖) (mem_univ (primary q)),
    ←mul_prod_erase _ (fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => ‖σ z‖) hmem,mirror_norm,primary_eval,hz,
    ←mul_assoc,←sq] at hh
  have hl : (∏ σ ∈ U, ‖σ z‖) ≤ ((n:ℝ)*H)^((minpoly ℤ q).natDegree-2) *
      (∏ σ ∈ U, f σ)^n := by
    have hl' : (∏ σ ∈ U, ‖σ z‖) ≤ ∏ σ ∈ U, ((n:ℝ)*H * (f σ)^n) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hb σ)
    rwa [prod_mul_distrib,prod_const,hu,prod_pow] at hl'
  have hu' := hh.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  have hm' := mul_le_mul_of_nonneg_left hu' (sq_nonneg ((max 1 ‖q‖)^n))
  rw [hm]
  convert hm' using 1 <;> ring

theorem diameter_max (hi : IsIntegral ℤ q) (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ‖x-y‖ ≤ (n:ℝ)*H*(max 1 ‖q‖)^n := by
  obtain ⟨z,hz,_,hb⟩ := difference_lift hi hx hy
  have hh := hb (primary q)
  rwa [primary_eval,hz,primary_eval,AdjoinSimple.algebraMap_gen] at hh

end ComplexGap


end Directions.Critical
