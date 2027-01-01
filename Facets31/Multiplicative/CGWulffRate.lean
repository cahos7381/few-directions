/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! First let the simplex radius grow and then enlarge the fixed translation width factor. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Real

variable {d r n k : ℕ} {s a b K M w ε x J : ℝ}

theorem vanishes (x : ℝ) :
    Tendsto (fun n : ℕ => x/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem major_limit (hd : 1≤d) (a b K : ℝ) :
    Tendsto (fun n : ℕ => normMajor d a b K n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (((vanishes 1).const_add 1).pow d).div_atTop hl
  have h2 := ((vanishes 1).pow d).const_mul ((d:ℝ)+2)
  have h3 := (((vanishes (b+1)).const_add 1).pow d).const_mul a
  have h4 := ((tendsto_const_nhds (x:=log (K*(b+2)))).div_atTop hl).const_add 1
  simpa only [normMajor,add_zero,one_pow,mul_one,zero_pow (show d≠0 by omega),mul_zero,zero_add] using
    h1.add ((h2.add h3).mul h4)

theorem rate_limit (hd : 1≤d) (a b K s M w : ℝ) :
    Tendsto (fun n : ℕ => (factor d s M w n)^d*normMajor d a b K n/d) atTop
      (𝓝 (((d:ℝ)+s/M)^d*a/d)) := by
  have h := (vanishes (s*(w+1))).const_add ((d:ℝ)+s/M)
  simpa only [factor,add_zero] using ((h.pow d).mul (major_limit hd a b K)).div_const (d:ℝ)

theorem choose_width (hd : 1≤d) (r : ℕ) (s : ℝ) (he : 0<ε) :
    ∃ M : ℕ, 1≤M ∧
      ((d:ℝ)+s/M)^d*(r/(d.factorial:ℝ))/d < r*(d:ℝ)^(d-1)/d.factorial+ε := by
  have ht := ((((vanishes s).const_add (d:ℝ)).pow d).mul_const
    (r/(d.factorial:ℝ))).div_const (d:ℝ)
  have heq : ((d:ℝ)+0)^d*(r/(d.factorial:ℝ))/d = r*(d:ℝ)^(d-1)/d.factorial := by
    have hf : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hh : (d:ℝ)^d=(d:ℝ)^(d-1)*d := by rw [←pow_succ,Nat.sub_add_cancel hd]
    rw [add_zero,hh]
    field_simp
  rw [heq] at ht
  exact ((eventually_ge_atTop 1).and (ht.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists

theorem comparison (hd : 1≤d) (hn : 1<x) (ha : 0≤a) (hb : 0≤b)
    (hK : 1≤K) {L F : ℝ} (hL : x^d≤L) (hu : L≤major d a b K (x+1))
    (hj : 0≤J) (hf : J≤F/x) :
    J^d*L/log L ≤ F^d*normMajor d a b K x/d := by
  have hp : 0<x := by linarith
  have hl := log_pos hn
  have hd' : 0<(d:ℝ) := by positivity
  have hlog := log_le_log (by positivity) hL
  rw [log_pow] at hlog
  have hL' : 0<L := lt_of_lt_of_le (by positivity) hL
  have h₂ := hu.trans (major_next d ha hb hK hn)
  have hh := mul_le_mul (pow_le_pow_left₀ hj hf d) h₂ hL'.le
    (pow_nonneg (hj.trans hf) _)
  have h₃ := div_le_div₀ (le_trans (by positivity : 0≤J^d*L) hh) hh
    (by positivity : 0<(d:ℝ)*log x) hlog
  apply h₃.trans
  rw [div_pow]
  exact le_of_eq (by field_simp)

end Wulff

end ComplexGap

end Directions.Critical
