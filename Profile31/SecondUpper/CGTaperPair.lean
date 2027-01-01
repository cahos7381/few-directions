/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperRate
public import Profile31.SecondUpper.CGTaperDual

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Upper bound by finite duality, with a single rounding of the
target size. -/

open Real Tail

variable {N K : ℝ} {k : ℕ} {q : ℂ}

theorem budget_cap (hk : 1<K) (hl : 17≤log (log K)) :
    2*(K*(log (log K)+16/log (log K))/log K) ≤ K := by
  have hp := zero_lt_one.trans hk
  have hL := log_pos hk
  have hx : 0<log (log K) := by linarith
  have h := Tail.log_square hx hL
  have ht : 2*(log (log K)+16/log (log K)) ≤ log K := by
    have hh : 16/log (log K) ≤ 1 := (div_le_one hx).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
  rw [←mul_div_assoc,div_le_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

theorem quotient (hn : 2≤N) (hk : N≤K) (hl : 1≤log N) :
    N/log N ≤ K/log K := by
  have hn' : 0<N := by linarith
  have hk' : 0<K := by linarith
  have h₁ := log_pos (show 1<N by linarith)
  have h₂ := log_pos (show 1<K by linarith)
  have hu := log_le_sub_one_of_pos (show 0<K/N by positivity)
  rw [log_div hk'.ne' hn'.ne'] at hu
  field_simp at hu
  rw [div_le_div_iff₀ h₁ h₂]
  linarith only [hu,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hk)]

theorem compare (hn : 2≤N) (hk : N≤K) (hh : K≤2*N) (hl : 17≤log (log K)) :
    16≤log (log N) ∧
      N*(log (log N)+15/log (log N))/log N ≤ K*(log (log K)+16/log (log K))/log K := by
  obtain ⟨hlo,hhi⟩ := half_logs hn hk hh
  have hn' : 0<N := by linarith
  have hk' : 0<K := by linarith
  have hp := log_pos (show 1<N by linarith)
  have hx : 0<log (log N) := by linarith
  have hy : 0<log (log K) := by linarith
  have he : 15/log (log N) ≤ 16/log (log K) := by
    rw [div_le_div_iff₀ hx hy]
    linarith
  have hu := quotient hn hk (by linarith [log_le_sub_one_of_pos hp])
  have hv := add_le_add hhi he
  rw [mul_div_right_comm,mul_div_right_comm K]
  exact ⟨by linarith,mul_le_mul hu hv (by positivity)
    (div_nonneg hk'.le (log_pos (by linarith)).le)⟩

theorem pair (hq : q≠0) (hk : 2≤k) (hl : 17≤log (log k)) :
    ∃ B : Finset ℂ, 0 ∈ B ∧ 1 ∈ B ∧ B.card = k ∧
      ((1+(missed B q).card:ℕ):ℝ)*log k ≤ (k:ℝ)*(log (log k)+16/log (log k)) := by
  let b := (k:ℝ)*(log (log k)+16/log (log k))/log k
  let e := ⌊b⌋₊
  let n := k+1-e
  have hk' : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have hp := log_pos hk'
  have hb : 0≤b := by
    have hx : 0<log (log k) := by linarith
    unfold b
    positivity
  have he' : 1≤e := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    apply (one_le_div hp).mpr
    have hh : 1≤log (log k)+16/log (log k) := by
      have hx : 0<log (log k) := by linarith
      linarith [show 0<16/log (log k) by positivity]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k),
      log_le_sub_one_of_pos (show 0<(k:ℝ) by positivity)]
  have he : (e:ℝ)≤b := Nat.floor_le hb
  have ht : 2*e≤k := by
    have hh : 2*(e:ℝ)≤k := by
      have hu := budget_cap hk' hl
      unfold b at he
      linarith
    exact_mod_cast hh
  have h₁ : 3≤k := by
    have h : 3≤(k:ℝ) := by
      linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (show 0<(k:ℝ) by positivity)]
    exact_mod_cast h
  have hn : 2≤n := by unfold n;omega
  have hn' : n+e=k+1 := by unfold n;omega
  obtain ⟨hu,hv⟩ := compare (by exact_mod_cast hn : 2≤(n:ℝ))
    (by exact_mod_cast (show n≤k by omega)) (by exact_mod_cast (show k≤2*n by omega)) hl
  obtain ⟨A,h₀,h₁,hA,hJ⟩ := explicit (inv_ne_zero hq) hn hu
  have hi : 1+(joint A q⁻¹).card ≤ e :=
    Nat.le_floor (((le_div_iff₀ (log_pos (by exact_mod_cast (show 1<n by omega)))).mpr hJ).trans hv)
  obtain ⟨B,hB,hc,hm⟩ := enlarge (k:=k) hq (by omega : A.card+(joint A q⁻¹).card≤k)
  refine ⟨B,hB h₀,hB h₁,hc,(le_div_iff₀ hp).mp ?_⟩
  exact (Nat.cast_le.mpr (by omega : 1+(missed B q).card≤e)).trans he

end Directions.Critical.ComplexGap.Taper
