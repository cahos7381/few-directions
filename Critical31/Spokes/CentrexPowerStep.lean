/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

theorem power_gap {q : ℝ} (hg : 1 < q) {m n : ℕ}
    (hl : q^m < q^n) (hu : q^n < q^(m+1)) : False := by
  have := (pow_lt_pow_iff_right₀ hg).mp hl
  have := (pow_lt_pow_iff_right₀ hg).mp hu
  omega

theorem power_gap_one {q : ℝ} (hg : 1 < q) {n : ℕ}
    (hl : 1 < q^n) (hu : q^n < q) : False := by
  exact power_gap hg (m:=0) (by simpa only [pow_zero] using hl)
    (by simpa only [zero_add,pow_one] using hu)

theorem power_bound {q : ℝ} (hg : 1 < q) {n k : ℕ}
    (hl : q^k < q^n) : q^(k+1) ≤ q^n :=
  pow_le_pow_right₀ hg.le (Nat.succ_le_of_lt ((pow_lt_pow_iff_right₀ hg).mp hl))

theorem power_cubic_gap {q : ℝ} (hg : 1 < q) {n : ℕ}
    (he : q^3+q^2-q = q^n) : False := by
  have hp := zero_lt_one.trans hg
  have h₁ := mul_pos hp (sub_pos.mpr hg)
  have h₂ := mul_pos (mul_pos h₁ (sub_pos.mpr hg)) (show 0 < q+1 by linarith)
  exact power_gap hg (m:=3) (by rw [←he]; linarith) (by rw [←he]; norm_num; linarith)

namespace SpokeTriple.Layer

variable {Q : SpokeTriple} {q : ℝ} (G : Layer Q q)
include G

/-- The same power sandwich occurs for a skew triple at either scale. -/
theorem step_parameter (h : Q.T*Q.r = Q.a+1) {n : ℕ}
    (he : ((Q.a+1)*q-1)/Q.a = q^n) : Q.a = q⁻¹ := by
  have hp := G.pos
  have hg := G.grow
  have hq : q^1 < q^n := by
    rw [pow_one,←he,lt_div_iff₀ Q.pa]
    linarith
  have hq₂ := power_bound hg hq
  rw [← he,le_div_iff₀ Q.pa,show 1+1=(2:ℕ) by decide] at hq₂
  have ha : Q.a ≤ q⁻¹ := by
    rw [←one_div,le_div_iff₀ hp]
    by_contra! ht
    have := mul_pos (sub_pos.mpr hg) (sub_pos.mpr ht)
    linarith
  have hl : (q^2)⁻¹ ≤ Q.T*q⁻¹*Q.r-Q.a := by
    rw [mul_right_comm,h]
    rw [←one_div,div_le_iff₀ (pow_pos hp 2)]
    have hu : Q.a*q ≤ 1 := by rwa [← one_div,le_div_iff₀ hp] at ha
    have ht := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hg.le)
    field_simp
    linarith
  have hu : Q.T*q⁻¹*Q.r-Q.a < q⁻¹ := by
    rw [mul_right_comm,h]
    have hi := inv_lt_one_of_one_lt₀ hg
    have := mul_lt_mul_of_pos_left hi Q.pa
    linarith
  obtain ⟨k,_,hk⟩ := G.diff_power G.inv (sub_pos.mp ((inv_pos.mpr (pow_pos hp _)).trans_le hl))
  rw [hk] at hl hu
  have heq : k = 2 := by
    have h₁ := (inv_lt_inv₀ (pow_pos hp k) hp).mp hu
    have h₂ := (inv_le_inv₀ (pow_pos hp 2) (pow_pos hp k)).mp hl
    have hs : 1 < k := (pow_lt_pow_iff_right₀ hg).mp (by rwa [pow_one])
    have hs' := (pow_le_pow_iff_right₀ hg).mp h₂
    omega
  rw [heq,mul_right_comm,h] at hk
  rw [←one_div,eq_div_iff hp.ne']
  apply mul_right_cancel₀ (sub_pos.mpr hg).ne'
  field_simp at hk
  linarith

theorem step_stop (ha : Q.a = q⁻¹) {n : ℕ}
    (he : ((Q.a+1)*q^2-1)/Q.a = q^n) : False := by
  apply power_cubic_gap G.grow (n:=n)
  rw [←he,ha]
  have := G.pos
  field_simp
  ring

end SpokeTriple.Layer

end Directions.Critical
