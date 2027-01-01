/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.ExactGrowth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

open scoped Topology

theorem above_rate {M b : ℝ} (hM : 1≤M) (hb : M<b) (C D : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C+D*(n:ℝ)^d*M^n < b^n := by
  have hb' : 0<b := by linarith
  have h₁ : (1:ℝ)/b<1 := (div_lt_one hb').mpr (by linarith)
  have h₂ : M/b<1 := (div_lt_one hb').mpr hb
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h₁).const_mul C).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg (by linarith) hb'.le) h₂).const_mul D)
  rw [mul_zero,mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  rw [div_pow,div_pow,one_pow] at hn
  field_simp at hn
  linarith

theorem digits_rate (q : ℝ) (hi : IsIntegral ℤ q) :
    ∃ H : ℕ, ∀ H'≥H,
      Tendsto (fun n : ℕ => ((digits H' q n).card : ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 (mass q)) := by
  obtain ⟨H,h⟩ := digits_sandwich q hi
  have hm := mass_positive hi
  have h₁ : 1≤mass q := by
    let := IntermediateField.adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
    rw [mass_eq hi]
    exact one_le_prod₀ (fun _ _ => le_max_left ..)
  refine ⟨H,fun H' hH => tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ha.trans_le (by
      have hh := Real.rpow_le_rpow (pow_nonneg hm.le n) (h _ hH n).1
        (by positivity : 0≤(n:ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast hm.le hn.ne'] at hh)
  intro b hb
  let d := (minpoly ℤ q).natDegree
  have hb' := hm.trans hb
  filter_upwards [above_rate h₁ hb 1 ((H':ℝ)^d) d,eventually_gt_atTop 0] with n hu hn
  have ht : ((digits H' q n).card:ℝ) < b^n := by
    apply (h _ hH n).2.trans_lt
    rw [mul_pow,mul_comm ((n:ℝ)^_)]
    exact hu
  have hh := Real.rpow_lt_rpow (by positivity) ht (by positivity : 0<(n:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast hb'.le hn.ne'] at hh


end MeasureGrowth


end Directions.Critical
