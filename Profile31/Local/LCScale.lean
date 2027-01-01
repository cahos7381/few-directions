/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCOffsets
public import Profile31.Metrics.LCMetric
public import Profile31.Mahler.AQLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A finite estimate obtained by taking blocks of n digits.
The costs of the affine map and the translation need not coincide. -/

open Real

variable {A : Finset ℂ} {q : ℂ} {e r n H c D : ℕ}

theorem at_scale (F : Frame q n D ((n+1)^c) (offsets q H n)) (hD : 0<D) (hH : 2≤H)
    (hM : weightedMass q ^ n ≤ ((digits H q n).card:ℝ))
    (ha : A.Nonempty) (hd : Action A e q) (hs : Step A r 1) :
    (A.card:ℝ)*(n*log (weightedMass q) - (log D + c*log (n+1:ℝ) + D)) ≤
      (n:ℝ)*(e*(log A.card+D) + (digits H q n).card*(H*(r:ℝ)+4*e)) := by
  have hh := F.finite_bound (offset_nonempty q hH n) hD (by positivity)
    ha hd (offset_moves hd hs H n)
  obtain ⟨_,hq,_⟩ := hd
  have hp := zero_lt_one.trans_le (Height.one_le_mass q)
  have hm := log_le_log (pow_pos hp n) hM
  rw [log_pow] at hm
  rw [offset_count hq,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  push_cast at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg A.card)]

theorem log_block (D c : ℕ) :
    Tendsto (fun n : ℕ => (log D+c*log (n+1:ℝ)+D) / (n:ℝ)) atTop (nhds 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) hn
  have hl : Tendsto (fun n : ℕ => log (n+1:ℝ)/(n+1:ℝ)) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have hu : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hn
  have hv : Tendsto (fun n : ℕ => (n+1:ℝ)/(n:ℝ)) atTop (nhds 1) := by
    apply (show Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (nhds 1) by
      simpa using hu.const_add 1).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [add_div,div_self (by positivity)]
  have hq : Tendsto (fun n : ℕ => log (n+1:ℝ)/n) atTop (nhds 0) := by
    apply (show Tendsto (fun n : ℕ => log (n+1:ℝ)/(n+1:ℝ)*((n+1:ℝ)/n)) atTop (nhds 0)
      by simpa only [zero_mul] using hl.mul hv).congr'
    exact Eventually.of_forall fun _ => div_mul_div_cancel₀ (by positivity)
  have h₁ : Tendsto (fun n : ℕ => log D/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hn
  have h₂ : Tendsto (fun n : ℕ => (D:ℝ)/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hn
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using (h₁.add (hq.const_mul (c:ℝ))).add h₂

end LocalSize

end ComplexGap

end Directions.Critical
