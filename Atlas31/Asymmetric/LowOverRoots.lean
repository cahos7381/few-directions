/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowModels
public import Directions.Arithmetic.Arithmetic28Cross
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Polynomial

variable {K : IntermediateField ℚ ℝ}

theorem h_cubic : h^3=h^2+1 := by
  rw [pow_succ,sq,mul_comm]
  exact cubic.2.2.law

theorem k_sqrt : 2*k-1 = Real.sqrt 3 := by
  have he := last.2.2.law
  have hh : (2*k-1)^2=3 := by nlinarith
  rw [←hh,Real.sqrt_sq (by linarith [last.1])]

theorem g_sqrt : 2*g-1 = Real.sqrt 5 := by
  have hh : (2*g-1)^2=5 := by nlinarith [g_sq]
  rw [←hh,Real.sqrt_sq (by linarith [g_pos])]

private theorem twice_iff {x y : ℝ} (he : 2*x-1 = y) : x ∈ K ↔ y ∈ K := by
  have ht : (2:ℝ) ∈ K := by norm_num
  constructor
  · intro hx
    rw [←he]
    exact K.sub_mem (K.mul_mem ht hx) K.one_mem
  intro hy
  rw [show x=(y+1)/2 by linarith]
  exact K.div_mem (K.add_mem hy K.one_mem) ht

theorem k_mem_iff : k ∈ K ↔ Real.sqrt 3 ∈ K := twice_iff k_sqrt
theorem g_mem_iff : g ∈ K ↔ Real.sqrt 5 ∈ K := twice_iff g_sqrt

theorem h_integral : IsIntegral ℤ h := by
  refine ⟨X^3-(X^2+1),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_X_pow,degree_one]
    norm_num
  simp [h_cubic]

theorem h_notMem_bot : h ∉ (⊥ : IntermediateField ℚ ℝ) := by
  intro hh
  have hr : h ∈ Set.range Rat.cast := IntermediateField.mem_bot.mp hh
  obtain ⟨n,hn⟩ := h_integral.mem_range_ratCast_iff.mp hr
  have h₁ : 1 < (n:ℝ) := by rw [hn];linarith [cubic.1]
  have h₂ : (n:ℝ) < 2 := by rw [hn];linarith [cubic.2.1]
  have h₁' : 1 < n := by exact_mod_cast h₁
  have h₂' : n < 2 := by exact_mod_cast h₂
  omega

end ShortAsym

end Directions.Critical
