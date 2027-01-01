/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A universal logarithmic estimate for a fixed number of shifted digit layers. -/

namespace ComplexGap

namespace Two

open Real Fill

variable {L : ℝ} {d C H n k : ℕ}

def major (d C H n : ℕ) := if n=1 then 1 else (C*H)^((n+C)*d)

theorem major_pos (d : ℕ) (hc : 2≤C) (hh : 1≤H) (n : ℕ) :
    1≤major d C H n := by
  unfold major
  split
  · exact le_rfl
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by omega) hh)

theorem major_log (hc : 2≤C) (hh : 1≤H) (hn : 1≤n) (hk : 2≤k)
    (hu : k<(n+1)^3*major d C H (n+1)) :
    log k ≤ 3*log ((n:ℝ)+1)+((n:ℝ)+1+C)*(d*log ((C:ℝ)*H)) := by
  rw [major,ite_eq_right (show n+1≠1 by omega)] at hu
  have h : (k:ℝ) ≤ ((n:ℝ)+1)^3*((C:ℝ)*H)^((n+1+C)*d) := by exact_mod_cast hu.le
  have hv := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hv
  push_cast at hv
  linarith only [hv]

def logFactor (d C : ℕ) : ℝ :=
  d*(2*(C:ℝ)*(4+(2+C)*d)+2)

theorem logFactor_nonneg (d C : ℕ) : 0≤logFactor d C := by
  unfold logFactor
  positivity

theorem major_growth (hc : 2≤C) (hl : 2≤L) (hn : 1≤n)
    (hh : L≤H) (hh' : (H:ℝ)≤L+1)
    (hs : L≤3*log ((n:ℝ)+1)+((n:ℝ)+1+C)*(d*log ((C:ℝ)*H))) :
    (d:ℝ)*log ((C:ℝ)*H) ≤ logFactor d C*(1+log n) := by
  let A := 4+(2+(C:ℝ))*d
  let X := log ((C:ℝ)*H)
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ (C:ℝ) := by exact_mod_cast (show 1≤C by omega)
  have h₂ : 1 ≤ (H:ℝ) := by linarith
  have hp : 0<A := by unfold A;positivity
  have hx : 0≤X := log_nonneg (one_le_mul_of_one_le_of_one_le h₁ h₂)
  have hv : (H:ℝ) ≤ A*n*(1+X) := by
    have ht : log ((n:ℝ)+1) ≤ n := by
      linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]
    have hu : (n:ℝ)+1+C ≤ (2+C)*n := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg d) hx)
    change L≤3*log ((n:ℝ)+1)+((n:ℝ)+1+C)*(d*X) at hs
    unfold A
    nlinarith only [hs,ht,hh',h₃,h₀,mul_nonneg (Nat.cast_nonneg n) hx,
      mul_nonneg (show 0≤(2+(C:ℝ))*d by positivity) (Nat.cast_nonneg n)]
  have hl' : 0≤log n := log_nonneg h₀
  have hu : X ≤ (2*(C:ℝ)*A+2)*(1+log n) := by
    have hb := log_le_log (show 0<(C:ℝ)*H by positivity)
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg C))
    change X ≤ log ((C:ℝ)*(A*n*(1+X))) at hb
    rw [←mul_assoc (C:ℝ),←mul_assoc (C:ℝ),log_mul (by positivity)
      (by positivity),log_mul (by positivity) (by positivity)] at hb
    change X ≤ log ((C:ℝ)*A)+log n+log (1+X) at hb
    have hg := log_le_sub_one_of_pos (show 0 < (1+X)/2 by positivity)
    rw [log_div (by positivity) (by norm_num)] at hg
    nlinarith only [hb,hg,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      log_le_sub_one_of_pos (show 0<(C:ℝ)*A by positivity),
      mul_nonneg (show 0≤(C:ℝ)*A by positivity) hl']
  unfold logFactor
  rw [mul_assoc (d:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

def logLead (d C : ℕ) : ℝ := 3+(C:ℝ)*logFactor d C

def logScale (d C : ℕ) : ℝ := logLead d C+2*logFactor d C

def logErr (d C s w : ℕ) : ℝ :=
  logLead d C+logFactor d C+(s:ℝ)*(w+1)*logScale d C

theorem logScale_nonneg (d C : ℕ) : 0≤logScale d C := by
  have := logFactor_nonneg d C
  unfold logScale logLead
  positivity

theorem comparison (hc : 2≤C) (hl : 2≤L) (hn : 1≤n)
    (hh : L≤H) (hh' : (H:ℝ)≤L+1)
    (hs : L≤3*log ((n:ℝ)+1)+((n:ℝ)+1+C)*(d*log ((C:ℝ)*H))) (s w : ℕ) :
    L ≤ logScale d C*n^2 ∧
      (1/(n:ℝ)+2*s/(H:ℝ)+(s:ℝ)*(w+1)/(n:ℝ)^2)*L ≤
        d*log L+(d*log C+2*s)+d/L+err (logErr d C s w) n := by
  have hb := major_growth hc hl hn hh hh' hs
  have hp : 0<L := by linarith
  have hH : 0<(H:ℝ) := hp.trans_le hh
  have ht : L ≤ logLead d C*(1+log n)+((n:ℝ)+1)*(d*log ((C:ℝ)*H)) := by
    have hv := one_log (show 1≤(n:ℝ) by exact_mod_cast hn)
    unfold logLead
    linarith only [hs,hv,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)]
  have hu := logFactor_nonneg d C
  have hv : 0≤logLead d C := by unfold logLead;positivity
  obtain ⟨h₁,h₂⟩ := AnyFill.growth_control hn hv hu (show 0≤(s:ℝ)*(w+1) by positivity) hb ht
  have h₃ : 2*s/(H:ℝ)*L ≤ 2*s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hH]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hc' : 0 < (C:ℝ) := by positivity
  have h₄ : log ((C:ℝ)*H) ≤ log L + log C + 1/L := by
    have h := log_le_sub_one_of_pos (show 0 < (H:ℝ)/L by positivity)
    rw [log_div hH.ne' hp.ne'] at h
    have h' : (H:ℝ)/L ≤ 1+1/L := by
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith
    rw [log_mul hc'.ne' hH.ne']
    linarith only [h,h']
  refine ⟨h₁,?_⟩
  unfold logErr logScale
  have he := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg d)
  rw [mul_add,mul_one_div] at he
  linarith only [h₂,h₃,he]

end Two

end ComplexGap

end Directions.Critical
