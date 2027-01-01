/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassExtension
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! The transfer map respects every polynomial relation, including
relations between finite binary sums. -/

open Polynomial Complex

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)

theorem snd_power (a : ℂ) (c : ℝ) (x : ℂ × V) (n : ℕ) :
    (((D.extendT a c)^n) x).2 = (D.T^n) x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' D.T,mul_apply_eq_comp,mul_apply_eq_comp,
      extendT_apply];exact congrArg D.T ih

theorem snd_poly (a : ℂ) (c : ℝ) (x : ℂ × V) (p : ℂ[X]) :
    ((aeval (D.extendT a c) p) x).2 = (aeval D.T p) x.2 := by
  induction p using Polynomial.induction_on' with
  | add p q ih ig => simp only [map_add,LinearMap.add_apply,Prod.snd_add,ih,ig]
  | monomial n b =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,mul_apply_eq_comp,
      LinearMap.smul_apply,one_apply_eq_self,Prod.smul_snd,snd_power]

theorem extend_zero (a : ℂ) (c : ℝ) {p : ℂ[X]} (h : aeval D.T p=0) :
    aeval (D.extendT a c) ((X-C a)*p)=0 := by
  rw [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    LinearMap.zero_apply,sub_eq_zero]
  have hs := D.snd_poly a c x p
  rw [h,LinearMap.zero_apply] at hs
  rw [D.extendT_apply]
  apply Prod.ext <;> simp [hs]

end Expansion

def Admits (p : ℂ[X]) (m : ℝ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (D : Expansion V m), aeval D.T p = 0

theorem list_expansion (l : Multiset ℂ) :
    Admits (l.map (fun a => X-C a)).prod ((l.map (fun z => max (1:ℝ) ‖z‖)).prod ^ 2) := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,one_pow]
    refine ⟨Fin 0 → ℂ,inferInstance,inferInstance,Expansion.blank _,?_⟩
    exact Subsingleton.elim _ _
  | cons a l ih =>
    obtain ⟨V,inst₁,inst₂,D,h⟩ := ih
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,mul_pow]
    by_cases ha : 1 < ‖a‖
    · rw [max_eq_right ha.le,Complex.sq_norm]
      have h₀ : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
      have hs : 0 ≤ normSq a-1 := by rw [normSq_eq_norm_sq];nlinarith
      let c := Real.sqrt (normSq a-1)
      have hc : c*c=normSq a-1 := Real.mul_self_sqrt hs
      exact ⟨ℂ × V,inferInstance,inferInstance,D.extend a c h₀ hc,D.extend_zero a c h⟩
    rw [max_eq_left (le_of_not_gt ha),one_pow,one_mul]
    exact ⟨V,inst₁,inst₂,D,by rw [map_mul,h,mul_zero]⟩

theorem algebraic_expansion {q : ℝ} (hi : IsIntegral ℤ q) :
    Admits ((minpoly ℤ q).map (algebraMap ℤ ℂ)) (mass q ^ 2) := by
  let p := (minpoly ℤ q).map (algebraMap ℤ ℂ)
  have hh := list_expansion p.roots
  have hs : p.Splits := IsAlgClosed.splits p
  have hm : p.Monic := (minpoly.monic hi).map (algebraMap ℤ ℂ)
  rw [←hs.eq_prod_roots_of_monic hm] at hh
  exact hh

end MeasureGrowth

end Directions.Critical
