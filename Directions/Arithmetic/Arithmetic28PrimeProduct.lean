module

public import Directions.Arithmetic.Arithmetic28EulerGamma
import Mathlib.Data.Nat.Prime.Int

/-!
# Removal of the prime-power cutoff

For each prime p ≤ n the logarithm series is truncated immediately before
the first power exceeding n. The resulting error is at most 2/n per prime.
Chebyshev's upper bound then makes the total error tend to zero.
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

def primeLog (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, log (1 - (p:ℝ)⁻¹)

private lemma total_by_prime (n : ℕ) :
    total n = ∑ p ∈ n.primesLE, ∑ k ∈ range (Nat.log p n), atom (p^(k+1)) := by
  rw [total, Nat.floor_natCast, ← sum_filter_of_ne (p := IsPrimePow)
    (fun d _ hd => vonMangoldt_ne_zero_iff.mp
      (fun h => hd (by simp [atom, weight, h])))]
  symm
  rw [sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij (fun a _ => a.1^(a.2+1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨p,k⟩ h
    obtain ⟨hp,hk⟩ := mem_sigma.mp h
    obtain ⟨hpn, hp⟩ := Nat.mem_primesLE.mp hp
    have hn := hp.pos.trans_le hpn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,
      Nat.pow_le_of_le_log hn.ne' (mem_range.mp hk)⟩,
      (isPrimePow_nat_iff _).mpr ⟨p,k+1,hp,Nat.succ_pos _,rfl⟩⟩
  · rintro ⟨p,k⟩ hp ⟨q,j⟩ hq he
    have hp' : Nat.Prime p := (Nat.mem_primesLE.mp (mem_sigma.mp hp).1).2
    have hq' : Nat.Prime q := (Nat.mem_primesLE.mp (mem_sigma.mp hq).1).2
    obtain ⟨rfl,hkj⟩ := hp'.pow_inj' hq' (Nat.succ_ne_zero k) (Nat.succ_ne_zero j) he
    rw [Nat.succ.inj hkj]
  · intro d hd
    obtain ⟨hd,hpow⟩ := mem_filter.mp hd
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hpow
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hkn := (mem_Icc.mp hd).2
    have hpn : p ≤ n :=
      (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (Nat.succ_ne_zero k))).trans hkn
    refine ⟨⟨p,k⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hp⟩, ?_⟩,rfl⟩
    exact mem_range.mpr (Nat.le_log_of_pow_le hp.one_lt hkn)

private lemma atom_power {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    atom (p^(k+1)) = (p:ℝ)⁻¹ ^ (k+1) / (k+1:ℝ) := by
  rw [atom, weight, vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow, inv_pow]
  push_cast
  have hl := hp.log_ne_zero
  have h₀ := hp.ne_zero
  field_simp

private lemma prime_error {n p : ℕ} (hn : 0<n) (hp : Nat.Prime p) :
    |(∑ k ∈ range (Nat.log p n), atom (p^(k+1))) + log (1 - (p:ℝ)⁻¹)| ≤ 2 / n := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  have hx : |(p:ℝ)⁻¹| < 1 := by rw [abs_of_pos (by positivity)]; linarith
  simp_rw [atom_power hp]
  apply (Real.abs_log_sub_add_sum_range_le hx _).trans
  rw [abs_of_pos (by positivity), inv_pow]
  have he : (n:ℝ) < (p:ℝ)^(Nat.log p n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self hp.one_lt n
  calc
    _ ≤ (n:ℝ)⁻¹ / (1/2) := by
      exact div_le_div₀ (by positivity) (inv_anti₀ hn₀ he.le) (by norm_num) (by linarith)
    _ = 2 / n := by ring

lemma truncation_bound {n : ℕ} (hn : 0<n) :
    |total n + primeLog n| ≤ (n.primeCounting:ℝ) * (2 / n) := by
  rw [total_by_prime, primeLog, ← sum_add_distrib, ← Nat.primesLE_card_eq_primeCounting,
    ← nsmul_eq_mul, ← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p hp => prime_error hn (Nat.mem_primesLE.mp hp).2)

lemma truncation_limit :
    Tendsto (fun n : ℕ => total n + primeLog n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2*(log 4 + 1))).div_atTop
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hh := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  filter_upwards [hh, eventually_gt_atTop 0] with n hn h₀
  rw [Nat.floor_natCast] at hn
  rw [sub_zero, Real.norm_eq_abs]
  apply (truncation_bound h₀).trans
  apply (mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ 2/n by positivity)).trans
  simp only [Function.comp_apply]
  rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

theorem prime_log_limit :
    Tendsto (fun n : ℕ => Real.log (Real.log n) + primeLog n) atTop
      (𝓝 (-eulerMascheroniConstant)) := by
  have h := truncation_limit.sub (total_mertens.comp tendsto_natCast_atTop_atTop)
  rw [zero_sub] at h
  exact h.congr fun n => by simp only [Function.comp_apply]; ring

end Directions.Arithmetic.Mertens
