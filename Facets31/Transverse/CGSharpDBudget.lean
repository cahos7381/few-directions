/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Rounding the enlarged size once suffices for duality. -/

open Real

variable {d : ℕ} {k K l : ℝ}

theorem rounding_room (hd : 1≤d) (hk : 1<k) (hl : 64≤log (log k)) :
    log k ≤ k*((d:ℝ)/log (log k)) := by
  have hp := zero_lt_one.trans hk
  have hL := log_pos hk
  have hx : 0<log (log k) := by linarith
  have ht := Tail.log_square hL hp
  rw [←mul_div_assoc,le_div_iff₀ hx]
  exact (mul_le_mul_of_nonneg_left (log_le_self hL.le) hL.le).trans
    ((by simpa [pow_two] using ht : log k*log k≤k).trans
      (le_mul_of_one_le_right hp.le (Nat.one_le_cast.mpr hd)))

def budget (d : ℕ) (k : ℝ) := k*(main d (log (log k))+20*d/log (log k))/log k

theorem budget_bounds (hd : 1≤d) (hk : 1<k) (hl : 64≤log (log k)) (ha : (d:ℝ)^2≤log k) :
    0≤budget d k ∧ budget d k≤k/(log (log k))^2 := by
  have hp := zero_lt_one.trans hk
  have hL := log_pos hk
  have hx : 0<log (log k) := by linarith
  have hv : 0≤main d (log (log k)) := le_trans (by positivity) (main_lower hd ha)
  constructor
  · unfold budget
    positivity
  have ht : 20*(d:ℝ)/log (log k) ≤ d := by
    rw [div_le_iff₀ hx,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hh : main d (log (log k))+20*d/log (log k) ≤ log k/(log (log k))^2 := by
    apply le_trans _ (base_large hL hl ha)
    linarith only [ht,main_upper d (log (log k))]
  apply (div_le_iff₀ hL).mpr
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    using mul_le_mul_of_nonneg_left hh hp.le

theorem compare_logs (hk : 1<k) (hl : 64≤log (log k))
    (h : k≤K) (h' : K≤k+k/(log (log k))^2) :
    log (log k)≤log (log K) ∧ log (log K)≤log (log k)+1/log (log k) := by
  have hp := zero_lt_one.trans hk
  have hK := hp.trans_le h
  have hL := log_pos hk
  have hL' := log_pos (hk.trans_le h)
  have hx : 0<log (log k) := by linarith
  refine ⟨log_le_log hL (log_le_log hp h),?_⟩
  have hu := log_le_sub_one_of_pos (show 0<K/k by positivity)
  rw [log_div hK.ne' hp.ne'] at hu
  have hh : K/k≤1+1/(log (log k))^2 := by
    rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact h'
  have hv := log_le_sub_one_of_pos (show 0<log K/log k by positivity)
  rw [log_div hL'.ne' hL.ne'] at hv
  have h₁ : 1/(log (log k))^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h₂ : log K/log k≤1+1/log (log k) := by
    rw [div_le_iff₀ hL,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    have hr : 1≤log k/log (log k) := (one_le_div hx).mpr (log_le_self hL.le)
    linarith only [hu,hh,h₁,hr]
  linarith only [hv,h₂]

theorem compare_values (hd : 1≤d) (hk : 1<k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (h : k≤K) (h' : K≤k+k/(log (log k))^2) :
    K*(main d (log (log K))+16*d/log (log K)) ≤
      k*(main d (log (log k))+19*d/log (log k)) := by
  let l := log (log k)
  let l' := log (log K)
  have hp := zero_lt_one.trans hk
  have hK := hp.trans_le h
  obtain ⟨hu,hv⟩ := compare_logs hk hl h h'
  change l≤l' at hu
  change l'≤l+1/l at hv
  change 64≤l at hl
  have hx : 0<l := by linarith
  have hd' : 0<(d:ℝ) := by positivity
  have hs : 0≤main d l := le_trans (by positivity) (main_lower hd ha)
  have ht : main d l'+16*d/l' ≤ main d l+17*d/l := by
    have h₁ : 16*(d:ℝ)/l'≤16*d/l := by gcongr
    have h₂ := mul_le_mul_of_nonneg_left hv hd'.le
    unfold main
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hh : main d l+17*d/l ≤ 2*d*l := by
    have h₁ : 17*(d:ℝ)/l≤d*l := by field_simp;nlinarith
    linarith only [h₁,main_upper d l]
  calc
    _ ≤ K*(main d l+17*d/l) := mul_le_mul_of_nonneg_left ht hK.le
    _ ≤ (k+k/l^2)*(main d l+17*d/l) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ k*(main d l+17*d/l)+k/l^2*(2*d*l) := by
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity)) _
    _ = _ := by change _ = k*(main d l+19*d/l);field_simp;ring

theorem floor_lower (hd : 1≤d) (hk : 1<k) (hl : 64≤log (log k)) :
    k*(main d (log (log k))+19*d/log (log k)) ≤ (⌊budget d k⌋₊:ℝ)*log k := by
  have hu := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (budget d k)).le (log_pos hk).le
  rw [show budget d k*log k=k*(main d (log (log k))+20*d/log (log k)) from
    div_mul_cancel₀ _ (log_pos hk).ne'] at hu
  have hv := rounding_room hd hk hl
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]

end Directions.Critical.ComplexGap.SharpD
