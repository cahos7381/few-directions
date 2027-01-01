/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Factorial saving in a simplex and the scale at which the block fits. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open Real

namespace Scale

variable {D F L s n : ℝ} (S : Scale D F L s n)

include S

theorem width_log : log (n*(s+D)) ≤ log L+2*(2*D+F+1)/log L := by
  have hn : 0<n := by linarith only [S.height]
  have hs : 0<s := by linarith only [S.width]
  have hL := S.pos
  have hl := S.log_pos
  have hd := S.dim
  have hf := S.fact
  have hA : s+D ≤ slope D F L+(2*D+F+1) := by
    have hp : 0≤buffer D F/log L := by unfold buffer;positivity
    unfold slope
    linarith only [hp,S.finish]
  have hB : n*log L ≤ 2*L := by
    linarith only [mul_le_mul_of_nonneg_left S.lower hn.le,S.low]
  have hs' : n*(s+D)-L≤n*(2*D+F+1) := by
    linarith only [mul_le_mul_of_nonneg_left hA hn.le,S.low]
  have h := log_le_sub_one_of_pos (show 0<n*(s+D)/L by positivity)
  rw [log_div (by positivity) hL.ne'] at h
  have h' : n*(s+D)/L-1≤2*(2*D+F+1)/log L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs' hl.le,
      mul_le_mul_of_nonneg_right hB (by positivity : 0≤2*D+F+1)]
  linarith only [h,h']

theorem budget : n*(D*(log (n*(s+D))-1)-F)+D+(D+3)*log n ≤ L := by
  have hd := S.dim
  have hn : 0<n := by linarith only [S.height]
  have hl := S.log_pos
  have h1 : D+(D+3)*log n ≤ n*(2*D+3)/log L := by
    rw [le_div_iff₀ hl]
    calc
      _ ≤ ((2*D+3)*log L)*log L := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        linarith only [mul_le_mul_of_nonneg_left S.log_small (by positivity : 0≤D+3),
          le_mul_of_one_le_right (by positivity : 0≤D) (show 1≤log L by linarith only [S.large])]
      _ = (log L)^2*(2*D+3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right S.length (by positivity)
  have h2 := mul_le_mul_of_nonneg_left S.width_log (show 0≤n*D by positivity)
  have h3 := S.low
  unfold slope buffer at h3
  simp only [div_eq_mul_inv] at h1 h2 h3
  linarith only [h1,h2,h3]

end Scale

variable {d s n k : ℕ}

theorem log_cost (hs : 1≤s) (hn : 1≤n) (d : ℕ) :
    log ((n:ℝ)^3*(cap d s n:ℝ)) ≤
      (n:ℝ)*(d*(log ((n:ℝ)*(s+d))-1)-log d.factorial)+d+(d+3)*log n := by
  have hf : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hN : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : 0<(cap d s n:ℝ) := by exact_mod_cast cap_pos ..
  have hp : 0<(n:ℝ) := by positivity
  have hd : 0<(s:ℝ)+d := by positivity
  have hh := log_le_log (show 0<(cap d s n:ℝ)*(d.factorial:ℝ)^n by positivity)
    (show (cap d s n:ℝ)*(d.factorial:ℝ)^n ≤ (((s:ℝ)+d)^n*n.factorial)^d by
      exact_mod_cast cap_le d s n)
  rw [log_mul hc.ne' (by positivity),log_pow,log_pow,log_mul (by positivity) hN.ne',log_pow] at hh
  rw [log_mul (by positivity) hc.ne',log_pow,log_mul hp.ne' hd.ne']
  norm_num
  linarith only [hh,mul_le_mul_of_nonneg_left (Taper.factorial hn).2 (Nat.cast_nonneg (α:=ℝ) d)]

theorem cost (hk : 2≤k)
    (S : Scale d (log d.factorial) (log k) s n) :
    n^3*cap d s n≤k := by
  have hn : 1≤n := by exact_mod_cast S.height
  have hs : 1≤s := by exact_mod_cast S.width
  have hc : 0<(cap d s n:ℝ) := by exact_mod_cast cap_pos ..
  have hh := (log_cost hs hn d).trans S.budget
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hh

end TaperD

end ComplexGap

end Directions.Critical
