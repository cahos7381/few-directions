/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A uniform gap from the field norm

The distinguished embedding is real. Only the other embeddings must be
bounded. Four signed contributions cost a factor four at each such place.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.LatticeGap

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {D : ℕ} {B : ℝ} {x y z w : K}

def primary (σ : K →ₐ[ℚ] ℝ) : K →ₐ[ℚ] ℂ :=
  (Complex.ofRealAm.restrictScalars ℚ).comp σ

def others (σ : K →ₐ[ℚ] ℝ) : Finset (K →ₐ[ℚ] ℂ) := univ.erase (primary σ)

structure Controlled (σ : K →ₐ[ℚ] ℝ) (D : ℕ) (B : ℝ) (x : K) : Prop where
  integral : IsIntegral ℤ ((D:K)*x)
  bound : ∀ τ ∈ others σ, ‖τ x‖ ≤ B

def cost (σ : K →ₐ[ℚ] ℝ) (D : ℕ) (B : ℝ) : ℝ :=
  D * ((D:ℝ) * B) ^ (others σ).card

theorem cost_nonneg (σ : K →ₐ[ℚ] ℝ) (D : ℕ) (hB : 0 ≤ B) : 0 ≤ cost σ D B := by
  unfold cost
  positivity

theorem Controlled.sub (hx : Controlled σ D B x) (hy : Controlled σ D B y) :
    Controlled σ D (B+B) (x-y) := by
  constructor
  · rw [mul_sub]
    exact hx.integral.sub hy.integral
  intro τ hτ
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (hx.bound _ hτ) (hy.bound _ hτ))

theorem Controlled.four (hx : Controlled σ D B x) (hy : Controlled σ D B y)
    (hz : Controlled σ D B z) (hw : Controlled σ D B w) :
    Controlled σ D (4*B) ((x-y)-(z-w)) := by
  rw [show 4*B=B+B+(B+B) by ring]
  exact (hx.sub hy).sub (hz.sub hw)

theorem norm_ge_one (hz : IsIntegral ℤ z) (hne : z ≠ 0) :
    1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ z)‖ := by
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hz)
  have hn : m ≠ 0 := by
    rintro rfl
    rw [map_zero] at hm
    exact (Algebra.norm_ne_zero_iff.mpr hne) hm.symm
  rw [← hm,← IsScalarTower.algebraMap_apply,algebraMap_int_eq]
  change 1 ≤ ‖(m:ℂ)‖
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem Controlled.gap (hx : Controlled σ D B x) (hD : 0 < D) (hne : x ≠ 0) :
    1 ≤ cost σ D B * |σ x| := by
  have hne' := mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne' : (D:K) ≠ 0) hne
  have hl := norm_ge_one hx.integral hne'
  rw [Algebra.norm_eq_prod_embeddings,
    ← mul_prod_erase univ (fun τ : K →ₐ[ℚ] ℂ => τ ((D:K)*x)) (mem_univ (primary σ)),
    norm_mul] at hl
  have hfirst : ‖primary σ ((D:K)*x)‖ = (D:ℝ) * |σ x| := by
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    change _ * ‖((σ x:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [hfirst] at hl
  have hrest : ‖∏ τ ∈ others σ, τ ((D:K)*x)‖ ≤ ((D:ℝ) * B) ^ (others σ).card := by
    apply (Finset.norm_prod_le _ _).trans
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro τ hτ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hx.bound _ hτ) (Nat.cast_nonneg _)
  apply (hl.trans (mul_le_mul_of_nonneg_left hrest (by positivity))).trans
  unfold cost
  exact le_of_eq (by ring)

end Directions.LatticeGap
