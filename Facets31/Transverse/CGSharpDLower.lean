/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDDual
public import Profile31.SecondUpper.CGTaperPair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! A monotone lower bound survives the change of size in the dual
problem. -/

open IntermediateField Real

variable {k K d e : ℕ} {v : Fin d → ℂ} {q : ℂ} {A : Finset ℂ}

def main (d : ℕ) (l : ℝ) := (d:ℝ)*l-log (d.factorial:ℝ)

theorem main_lower (hd : 1≤d) {L : ℝ} (ha : (d:ℝ)^2≤L) :
    (d:ℝ)*(log L/2)≤main d (log L) := by
  rw [main,←scale_eq hd]
  exact mul_le_mul_of_nonneg_left (scale_bounds hd ha).1 (Nat.cast_nonneg _)

theorem main_upper (d : ℕ) (l : ℝ) : main d l ≤ (d:ℝ)*l :=
  sub_le_self _ (factorial_nonneg _)

theorem size_mono (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hK : k≤K)
    (h : (K:ℝ)*(main d (log (log K))-16*d/log (log K)) ≤ (e:ℝ)*log K) :
    (k:ℝ)*(main d (log (log k))-16*d/log (log k)) ≤ (e:ℝ)*log k := by
  have hx : 2≤(k:ℝ) := by exact_mod_cast hk
  have hy : (k:ℝ)≤K := by exact_mod_cast hK
  have hp := log_pos (show 1<(k:ℝ) by linarith)
  have hq := log_pos (show 1<(K:ℝ) by linarith)
  have hg := log_le_log hp (log_le_log (by linarith) hy)
  have hz : 0<log (log k) := by linarith
  have h₁ : main d (log (log k))≤main d (log (log K)) := by unfold main;gcongr
  have h₂ : 16*(d:ℝ)/log (log K)≤16*(d:ℝ)/log (log k) := by gcongr
  have h₃ : 16*(d:ℝ)/log (log k)≤main d (log (log k)) := by
    apply le_trans _ (main_lower hd ha)
    field_simp
    nlinarith
  have ht := Taper.quotient hx hy (by linarith [log_le_sub_one_of_pos hp])
  apply (div_le_iff₀ hp).mp
  rw [mul_div_right_comm]
  apply (mul_le_mul ht (sub_le_sub h₁ h₂) (sub_nonneg.mpr h₃) (by positivity)).trans
  rw [←mul_div_right_comm]
  exact (div_le_iff₀ hq).mpr h

theorem joint_lower (hd : 1≤d) (hk : 2≤A.card) (hl : 64≤log (log A.card))
    (ha : (d:ℝ)^2≤log A.card) (hs : Transcendental ℚ q) (hv : LinearIndependent ℚ⟮q⟯ v) :
    (A.card:ℝ)*(main d (log (log A.card))-16*d/log (log A.card)) ≤
      (joint A q v:ℝ)*log A.card := by
  let B := hull A q v
  have hc : B.card=A.card+joint A q v := hull_card ..
  have hB : A.card≤B.card := by omega
  have he := good_hull hs.ne_zero (Subset.refl B)
  have ht := total B q⁻¹ v
  have hm : (missed B q⁻¹ v).card ≤ joint A q v := by omega
  have hp := log_pos (show 1<(A.card:ℝ) by exact_mod_cast (show 1<A.card by omega))
  have hu := log_le_log (show 0<(A.card:ℝ) by positivity) (Nat.cast_le.mpr hB)
  have hv' : LinearIndependent ℚ⟮q⁻¹⟯ v := by rw [inv_field];exact hv
  have hh := simplex_lower_uniform hd (hk.trans hB) (hl.trans (log_le_log hp hu))
    (ha.trans hu) (inverse hs) hv'
  exact size_mono hd hk hl ha hB (hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm) (log_natCast_nonneg _)))

end Directions.Critical.ComplexGap.SharpD
