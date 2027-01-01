/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailStack

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! Numerical consequences of the matched-row inequality.
The same cubic peak appears in both terms and cancels at a fixed small
multiple of log k. -/

open Real

variable {k e n p w D M S L : ℝ}

theorem width_bound (hk : 0 < k) (he : 0 < e) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hkn : n*e ≤ k) (hkn' : k ≤ (n+1)*e) (hw : w ≤ n)
    (hpe : p ≤ e) (hpk : p ≤ k) (hm : 0 ≤ M) (hmw : M*p ≤ 2*(w+1)*e)
    (hd : D=M^2*p^3) :
    k^2-e*k+D/(32*e) ≤ width k e n p w * e := by
  have h₁ : k^2 ≤ ((2*n+1)*k-n*(n+1)*e)*e := by
    linarith only [mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr hkn')]
  have h₂ : D/(32*e) ≤ p*(w+1)^2*e/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (mul_nonneg hm hp) hmw 2
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_left h hp]
  have h₃ : p*w ≤ k :=
    (mul_le_mul_of_nonneg_left hw hp).trans
      ((mul_le_mul_of_nonneg_right hpe hn).trans (by rwa [mul_comm]))
  have h₄ : p*(3*w+1) ≤ 8*k := by linarith
  unfold width
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₄ he.le]

theorem log_square (h : 0 < log L) (hl : 0 < L) : (log L)^2 ≤ L := by
  have hh := log_le_sub_one_of_pos (show 0 < log L/2 by positivity)
  rw [log_div h.ne' (by norm_num)] at hh
  apply (log_le_log_iff (by positivity) hl).mp
  rw [log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem choose_scale (hk : 1 < k) (he : 0 < e)
    (hl : 30 ≤ log (log k)) (hc : e*log k ≤ k*log (log k)) :
    ∃ S : ℝ, 1≤S ∧ log (log k)-15 ≤ log S ∧
      e ≤ k ∧ e*log S ≤ k ∧ 15360*e*S ≤ k*log S := by
  have hk' : 0 < k := by linarith
  have hp := log_pos hk
  have hu := log_le_sub_one_of_pos hp
  have he' : e ≤ k := by
    apply le_of_mul_le_mul_right _ hp
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) hk'.le)
  let S := log k / (2:ℝ)^15
  have hs : 0<S := by unfold S; positivity
  have hh : log S = log (log k)-15*log 2 := by
    unfold S
    rw [log_div hp.ne' (by positivity),log_pow]
    norm_num
  have hb : log (log k)-15 ≤ log S := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv : 1 ≤ S := by linarith [log_le_sub_one_of_pos hs]
  have hlog : log S ≤ log (log k) := by linarith [log_nonneg (by norm_num : (1:ℝ)≤2)]
  refine ⟨S,hv,hb,he',?_,?_⟩
  · have hx : 0 < log (log k) := by linarith
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ e*log (log k)*log k := by gcongr
      _ = e*log k*log (log k) := by ring
      _ ≤ k*log (log k)*log (log k) := by gcongr
      _ = k*(log (log k))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_square hx hp) hk'.le
  have heq : 15360*e*S=15/32*(e*log k) := by unfold S;ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤15/32)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hk'.le)

theorem absorb (hk : 0 < k) (he : 0 < e) (hd : 0 ≤ D)
    (hkn : n*e ≤ k) (hs : 1≤S) (he' : e ≤ k)
    (h₁ : e*log S ≤ k) (h₂ : 15360*e*S ≤ k*log S)
    (hw : k^2-e*k+D/(32*e) ≤ width k e n p w * e)
    (hr : width k e n p w * log S-(2*n+1)*error k D S ≤ k*log k) :
    k*(log S-484) ≤ e*log k := by
  have h₃ : e*(2*n+1) ≤ 3*k := by linarith
  have h₄ : 3*k*(160*(D*S/k^2)) ≤ D/(32*e)*log S := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ hd]
  have ht : 0 ≤ error k D S := by
    have : 0 < S := by linarith
    unfold error
    positivity
  have hu := mul_le_mul_of_nonneg_right h₃ ht
  have hv := mul_le_mul_of_nonneg_right hw (log_nonneg hs)
  have hx := mul_le_mul_of_nonneg_right hr he.le
  have hy := mul_le_mul_of_nonneg_right h₁ hk.le
  apply le_of_mul_le_mul_left _ hk
  unfold error at hu hx
  linarith only [h₄,hu,hv,hx,hy]

theorem estimate (hk : 1 < k) (he : 0 < e) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hkn : n*e ≤ k) (hkn' : k ≤ (n+1)*e) (hw : w ≤ n)
    (hpe : p ≤ e) (hpk : p ≤ k) (hm : 0 ≤ M) (hmw : M*p ≤ 2*(w+1)*e)
    (hd : D=M^2*p^3)
    (hr : ∀ S : ℝ, 1≤S → width k e n p w * log S-(2*n+1)*error k D S ≤ k*log k) :
    k*(log (log k)-499) ≤ e*log k := by
  have hk' := zero_lt_one.trans hk
  have hL := log_pos hk
  by_cases hl : 30 ≤ log (log k)
  · by_cases hc : e*log k ≤ k*log (log k)
    · obtain ⟨S,hs,hb,he',h₁,h₂⟩ := choose_scale hk he hl hc
      have hg := width_bound hk' he hn hp hkn hkn' hw hpe hpk hm hmw hd
      have hd' : 0 ≤ D := hd ▸ by positivity
      exact (mul_le_mul_of_nonneg_left (by linarith : log (log k)-499 ≤ log S-484)
        hk'.le).trans (absorb hk' he hd' hkn hs he' h₁ h₂ hg (hr S hs))
    exact (mul_le_mul_of_nonneg_left (by linarith : log (log k)-499 ≤ log (log k))
      hk'.le).trans (le_of_not_ge hc)
  exact (mul_nonpos_of_nonneg_of_nonpos hk'.le (by linarith)).trans (by positivity)

end Directions.Critical.ComplexGap.Tail
