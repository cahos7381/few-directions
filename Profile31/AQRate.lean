/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQLower
public import Lehmer31.GrowthRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

open scoped Topology

/-- A common threshold works for any alphabet whose size is eventually
between that threshold and a fixed power of the word length. -/
theorem digits_rate_variable (q : ℂ) (hq : IsAlgebraic ℚ q) :
    ∃ H : ℕ, ∀ A : ℕ → ℕ, ∀ k : ℕ,
      (∀ᶠ n : ℕ in atTop, H≤A n ∧ A n≤n^k) →
      Tendsto (fun n : ℕ => ((digits (A n) q n).card : ℝ)^((n:ℝ)⁻¹))
        atTop (𝓝 (weightedMass q)) := by
  obtain ⟨H,h⟩ := digits_lower_algebraic q hq
  have h₁ := Height.one_le_mass q
  have hm := zero_lt_one.trans_le h₁
  refine ⟨H,fun A k ha => tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a hx
    filter_upwards [ha,eventually_gt_atTop 0] with n hh hn
    exact hx.trans_le (by
      have hu := Real.rpow_le_rpow (pow_nonneg hm.le n) (h _ hh.1 n)
        (by positivity : 0≤(n:ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast hm.le hn.ne'] at hu)
  intro b hb
  let d := (minpoly ℚ q).natDegree
  have hb' := hm.trans hb
  filter_upwards [ha,MeasureGrowth.above_rate h₁ hb 2 8 ((k+1)*d),
    eventually_gt_atTop 0] with n hh hu hn
  have ht : ((digits (A n) q n).card:ℝ) < b^n := by
    apply (digits_upper_algebraic hq (A n) n).trans_lt
    rw [pow_mul,pow_succ'] at hu
    apply lt_of_le_of_lt _ hu
    have hx : (A n:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast hh.2
    gcongr
  have he := Real.rpow_lt_rpow (by positivity) ht (by positivity : 0<(n:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast hb'.le hn.ne'] at he

theorem digits_rate_algebraic (q : ℂ) (hq : IsAlgebraic ℚ q) :
    ∃ H : ℕ, ∀ H'≥H,
      Tendsto (fun n : ℕ => ((digits H' q n).card : ℝ)^((n:ℝ)⁻¹))
        atTop (𝓝 (weightedMass q)) := by
  obtain ⟨H,h⟩ := digits_rate_variable q hq
  refine ⟨H,fun H' hH => h (fun _ => H') 1 ?_⟩
  filter_upwards [eventually_ge_atTop H'] with n hn
  exact ⟨hH,by rwa [pow_one]⟩

theorem digits_rate_power (q : ℂ) (hq : IsAlgebraic ℚ q) (k : ℕ) (hk : 0<k) :
    Tendsto (fun n : ℕ => ((digits (n^k) q n).card : ℝ)^((n:ℝ)⁻¹))
      atTop (𝓝 (weightedMass q)) := by
  obtain ⟨H,h⟩ := digits_rate_variable q hq
  refine h (fun n => n^k) k ?_
  filter_upwards [eventually_ge_atTop H] with n hn
  exact ⟨hn.trans (Nat.le_self_pow hk.ne' n),le_rfl⟩

theorem digits_cubic_rate (q : ℂ) (hq : IsAlgebraic ℚ q) :
    Tendsto (fun n : ℕ => ((digits (n^3) q n).card : ℝ)^((n:ℝ)⁻¹))
      atTop (𝓝 (weightedMass q)) :=
  digits_rate_power q hq 3 (by decide)

end ComplexGap


end Directions.Critical
