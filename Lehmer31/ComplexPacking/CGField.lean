/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase
public import Lehmer31.Digits.Garsia

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

theorem mass_eq (hi : IsIntegral ℤ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    mass q = ∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, max 1 ‖σ (AdjoinSimple.gen ℚ q)‖ := by
  have hq : IsIntegral ℚ q := hi.tower_top
  have he := MeasureGrowth.embeddings_product (adjoin.powerBasis hq) (fun z => max 1 ‖z‖)
  have eq : minpoly ℚ (AdjoinSimple.gen ℚ q) = minpoly ℚ q := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮q⟯ ℂ).injective,AdjoinSimple.algebraMap_gen]
  rw [adjoin.powerBasis_gen,eq,aroots_def,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    Polynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at he
  exact he.symm

theorem degree_eq (hi : IsIntegral ℤ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    Fintype.card (ℚ⟮q⟯ →ₐ[ℚ] ℂ) = (minpoly ℤ q).natDegree := by
  have hq : IsIntegral ℚ q := hi.tower_top
  rw [AlgHom.card,adjoin.finrank hq,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]

private theorem nat_gap {i j : ℕ} (hi : i<H) (hj : j<H) :
    ‖(i:ℂ)-(j:ℂ)‖ ≤ (H:ℝ) := by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hu : (i:ℝ)<H := by exact_mod_cast hi
  have hv : (j:ℝ)<H := by exact_mod_cast hj
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) i),(Nat.cast_nonneg (α:=ℝ) j)]

/-- Lift a complex difference of two digit sums to the simple number field,
with simultaneous estimates in every complex embedding. -/
theorem difference_lift (hi : IsIntegral ℤ q) (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ∃ z : ℚ⟮q⟯, algebraMap ℚ⟮q⟯ ℂ z=x-y ∧ IsIntegral ℤ z ∧
      ∀ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (n:ℝ)*H*(max 1 ‖σ (AdjoinSimple.gen ℚ q)‖)^n := by
  let α := AdjoinSimple.gen ℚ q
  have hα : algebraMap ℚ⟮q⟯ ℂ α=q := AdjoinSimple.algebraMap_gen ..
  have hint : IsIntegral ℤ α := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by rwa [hα])
  induction n generalizing x y with
  | zero =>
    rw [digits,mem_singleton] at hx hy
    exact ⟨0,by simp [hx,hy],isIntegral_zero,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,u,hu,rfl⟩ := digit_mem.mp hx
    obtain ⟨j,hj,v,hv,rfl⟩ := digit_mem.mp hy
    obtain ⟨z,hz,hz',hb⟩ := ih hu hv
    refine ⟨(i:ℚ⟮q⟯)-j+α*z,?_,((isIntegral_natCast i).sub (isIntegral_natCast j)).add
      (hint.mul hz'),?_⟩
    · rw [map_add,map_sub,map_mul,map_natCast,map_natCast,hα,hz]
      ring
    intro σ
    rw [map_add,map_sub,map_mul,map_natCast,map_natCast]
    let t := max 1 ‖σ α‖
    have ht : 1≤t := le_max_left ..
    have hd : ‖σ α‖≤t := le_max_right ..
    have hh : (H:ℝ) ≤ H*t^(n+1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
    calc
      _ ≤ ‖(i:ℂ)-(j:ℂ)‖+‖σ α*σ z‖ := norm_add_le ..
      _ ≤ H*t^(n+1)+t*((n:ℝ)*H*t^n) := by
        rw [norm_mul]
        exact add_le_add ((nat_gap hi hj).trans hh)
          (mul_le_mul hd (hb σ) (norm_nonneg _) (zero_le_one.trans ht))
      _ = _ := by
        change _ = (↑(n+1):ℝ)*H*t^(n+1)
        push_cast
        ring


end ComplexGap


end Directions.Critical
