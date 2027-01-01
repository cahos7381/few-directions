/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBMinimal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
variable {α β : L} {p k T : ℕ}

def block (α : L) (m n : ℕ) : ℝ :=
  ∑ σ : L →ₐ[ℚ] ℂ, ∑ τ : L →ₐ[ℚ] ℂ, Real.log ‖σ (α^m)-τ (α^n)‖

private theorem integral_sum (hi : IsIntegral ℤ β) :
    0 ≤ ∑ σ : L →ₐ[ℚ] ℂ, Real.log ‖σ β‖ := by
  by_cases he : β=0
  · simp [he]
  have hh := Real.log_nonneg (MeasureGrowth.norm_lower hi he)
  rw [Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr he))] at hh
  exact hh

theorem Good.self_nonneg (hm : Good α m) (hi : IsIntegral ℤ α) :
    0 ≤ block α m m := by
  have hh := integral_sum (integral_eval (hi.pow m) (derivative (minpoly ℤ (α^m))))
  apply hh.trans_eq
  unfold block
  refine sum_congr rfl fun σ _ => ?_
  have hn (τ : L →ₐ[ℚ] ℂ) (hτ : τ ∈ univ.erase σ) : ‖σ (α^m) - τ (α^m)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e => (mem_erase.mp hτ).1 (hm.embeddings e).symm))
  rw [hm.derive hi,norm_prod,Real.log_prod hn,sum_erase_eq_sub (mem_univ σ),
    sub_self,norm_zero,Real.log_zero,sub_zero]

private theorem Good.cross (hm : Good α m) (hn : Good α n)
    (hi : IsIntegral ℤ α) (hin : Function.Injective (fun k : ℕ => α^k)) (h : m≠n) :
    block α m n =
      ∑ σ : L →ₐ[ℚ] ℂ, Real.log ‖σ (aeval (α^m) (minpoly ℤ (α^n)))‖ := by
  unfold block
  refine sum_congr rfl fun σ _ => ?_
  rw [hn.evaluate hi,norm_prod,Real.log_prod]
  exact fun τ _ => norm_ne_zero_iff.mpr <| sub_ne_zero.mpr <|
    fun he => h (hm.exponent_eq hn hin σ τ he)

theorem Good.nonneg (hm : Good α m) (hn : Good α n)
    (hi : IsIntegral ℤ α) (hin : Function.Injective (fun k : ℕ => α^k)) :
    0 ≤ block α m n := by
  by_cases he : m=n
  · subst n
    exact hm.self_nonneg hi
  rw [hm.cross hn hi hin he]
  exact integral_sum (integral_eval (hi.pow m) _)

/-- Between the `p`-th powers and the original conjugates the integral
norm contains a factor of at least `p^d`. -/
theorem Good.boost (hp : Good α p) (hg : Good α 1) (hpr : Nat.Prime p)
    (hi : IsIntegral ℤ α) (hin : Function.Injective (fun k : ℕ => α^k)) :
    (Module.finrank ℚ L:ℝ)*Real.log p ≤ block α p 1 := by
  obtain ⟨β,hβ,he⟩ := frobenius_factor hi hpr
  have he' : aeval (α^p) (minpoly ℤ (α^1)) = (p:L)*β := by rwa [pow_one]
  have hσ (σ : L →ₐ[ℚ] ℂ) : σ ((p:L)*β) ≠ 0 := by
    rw [←he',hg.evaluate hi]
    exact prod_ne_zero_iff.mpr fun τ _ => sub_ne_zero.mpr <|
      fun hh => hpr.ne_one (hp.exponent_eq hg hin σ τ hh)
  have hlog (σ : L →ₐ[ℚ] ℂ) :
      Real.log ‖σ ((p:L)*β)‖=Real.log p+Real.log ‖σ β‖ := by
    have hn : σ β≠0 := by
      intro h
      apply hσ σ
      rw [map_mul,h,mul_zero]
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,
      Real.log_mul (by exact_mod_cast hpr.ne_zero) (norm_ne_zero_iff.mpr hn)]
  rw [hp.cross hg hi hin hpr.ne_one,he']
  simp only [hlog,sum_add_distrib,sum_const,card_univ,AlgHom.card,nsmul_eq_mul]
  exact le_add_of_nonneg_right (integral_sum hβ)

end ComplexGap.Dob


end Directions.Critical
