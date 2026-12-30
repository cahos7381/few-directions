module

public import Addenda.Asymptotics.Escape28SpectralMoment

/-!
# Two conditional obstructions for a band of central chords

These are statements about moment inequalities. The stationary-process
argument leading to the inequalities is separate.
-/

@[expose] public section
noncomputable section

open Real
open scoped Real

namespace Directions.BandGap.Escape28.Spectral

variable {W s u v : ℝ}

def commonU (W : ℝ) := 2*(moment W 1 1+moment W 0 2)
def commonV (W : ℝ) := 2*moment W 0 1
def sideU (W : ℝ) := 6*moment W 1 1-moment W 2 0-moment W 0 2
def sideV (W : ℝ) := 2*moment W 1 0

/-- Gaussian widths are tπ. -/
def Budget (s u v : ℝ) : Prop := ∀ t : ℝ, 0 < t → √π*t*u ≤ s*(2*v+t^2/18)

theorem moment_nonneg (h : 0 ≤ W) (h' : W ≤ 1) (i j : ℕ) : 0 ≤ moment W i j := by
  rw [moment_eval]
  have := sub_nonneg.mpr h'
  unfold entry axis lo hi
  positivity

theorem Budget.lower (h : Budget s u v) (hu : 0 < u) (hv : 0 < v) :
    9*π*u^2 ≤ 4*s^2*v := by
  have ht := h (6*√v) (by positivity)
  have hh : 3*√π*u ≤ 2*s*√v := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*√v by positivity)
    linarith only [ht,congrArg (s * ·) (sq_sqrt hv.le)]
  have hg := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt Real.pi_pos.le,sq_sqrt hv.le] at hg
  norm_num at hg
  exact hg

theorem center_values :
    commonU 1 = 17/72 ∧ commonV 1 = 2/15 ∧ sideU 1 = 125/504 ∧ sideV 1 = 16/105 := by
  norm_num [commonU,commonV,sideU,sideV,moment_eval,entry,axis,lo,hi]

theorem common_center (h : Budget s (commonU 1) (commonV 1)) :
    4335*π ≤ 4608*s^2 := by
  rw [center_values.1,center_values.2.1] at h
  linarith only [h.lower (by norm_num) (by norm_num)]

theorem side_center (h : Budget s (sideU 1) (sideV 1)) :
    1640625*π ≤ 1806336*s^2 := by
  rw [center_values.2.2.1,center_values.2.2.2] at h
  linarith only [h.lower (by norm_num) (by norm_num)]

theorem Budget.barrier (h : Budget s u v) (hv : 0 ≤ v)
    (h₀ : 5/3*(2*v+9/32) < 177/100*(9/4)*u) : 5/3 < s := by
  have hu : 0 < u := by linarith only [h₀,hv]
  have hp := mul_lt_mul_of_pos_right sqrt_pi_lower (show 0 < 9/4*u by positivity)
  have ht := h (9/4) (by norm_num)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*v+9/32 by positivity)
  linarith only [hp,ht,h₀]

theorem ratio (h : 99/100 ≤ W) (h' : W < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ W = (a+99/100)/(a+1) := by
  have hm := sub_pos.mpr h'
  let a := (W-99/100)/(1-W)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h) hm.le
  refine ⟨a,ha,(eq_div_iff (by positivity)).mpr ?_⟩
  unfold a
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem common_gap (h : 99/100 ≤ W) (h' : W ≤ 1) :
    5/3*(2*commonV W+9/32) < 177/100*(9/4)*commonU W := by
  rcases h'.eq_or_lt with rfl|hl
  · rw [center_values.1,center_values.2.1]
    norm_num
  obtain ⟨a,ha,rfl⟩ := ratio h hl
  norm_num [commonU,commonV,moment_eval,entry,axis,lo,hi]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
theorem side_gap (h : 99/100 ≤ W) (h' : W ≤ 1) :
    5/3*(2*sideV W+9/32) < 177/100*(9/4)*sideU W := by
  rcases h'.eq_or_lt with rfl|hl
  · rw [center_values.2.2.1,center_values.2.2.2]
    norm_num
  obtain ⟨a,ha,rfl⟩ := ratio h hl
  norm_num [sideU,sideV,moment_eval,entry,axis,lo,hi]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem central_band (h : 99/100 ≤ W) (h' : W ≤ 1)
    (hb : Budget s (commonU W) (commonV W) ∨ Budget s (sideU W) (sideV W)) :
    5/3 < s := by
  have hz : 0 ≤ W := by linarith only [h]
  rcases hb with p|p
  · exact p.barrier (mul_nonneg (by norm_num) (moment_nonneg hz h' 0 1)) (common_gap h h')
  exact p.barrier (mul_nonneg (by norm_num) (moment_nonneg hz h' 1 0)) (side_gap h h')

end Directions.BandGap.Escape28.Spectral
