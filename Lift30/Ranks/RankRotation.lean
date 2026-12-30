/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankDial

/-!
# Time translation cancels the choice of the clock unit
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def Rotated (θ θ' : Ratios) (j : ℤ) := ∀ e h, θ' e h = θ (j+e) (j+h)

def clockSpeed (θ : Ratios) := limsup (avg (dial θ)) atTop

def clock (θ : Ratios) (i : ℤ) := dial θ i / clockSpeed θ

variable {θ θ' : Ratios} {j e h : ℤ} {t : Clock} {τ : ℤ → ℝ} {b : ℝ}

theorem Rotated.peak (h : Rotated θ θ' j) (he : Peak θ' e) : Peak θ (j+e) := by
  intro i
  have hl := he (i-j)
  rw [h,add_sub_cancel] at hl
  exact hl

theorem Rotated.lengthAt (hr : Rotated θ θ' j) (e i : ℤ) :
    lengthAt θ (j+e) (j+i) - lengthAt θ (j+e) j = lengthAt θ' e i := by
  have hm (k : ℤ) := lengthAt_step θ (j+e) (j+k)
  have hn (k : ℤ) : ratio θ' k e = ratio θ (j+k) (j+e) := by simp only [ratio,hr k e]
  induction i using Int.induction_on with
  | zero => rw [add_zero,sub_self,lengthAt_zero]
  | succ i ih =>
    have hh := lengthAt_step θ' e i
    rw [hn] at hh
    rw [← add_assoc]
    linarith only [ih,hh,hm i]
  | pred i ih =>
    have hh := lengthAt_step θ' e (-(i:ℤ)-1)
    have hg := hm (-(i:ℤ)-1)
    rw [hn,sub_add_cancel,← add_sub_assoc] at hh
    rw [← add_sub_assoc,sub_add_cancel] at hg
    rw [← add_sub_assoc]
    linarith only [ih,hh,hg]

theorem Observes.convert (hr : Observes θ t) (he : Peak θ e) (hh : Peak θ h) (i : ℤ) :
    lengthAt θ h i = ratio θ e h * lengthAt θ e i := by
  apply tendsto_nhds_unique (hr.calibrate hh i)
  apply ((hr.finite (hh e)).mul (hr.calibrate he i)).congr'
  filter_upwards [hr.pos e] with n hn
  unfold lag
  rw [mul_comm]
  exact div_mul_div_cancel₀ hn.ne'

theorem Rotated.difference (hr : Rotated θ θ' j) (ht : Observes θ t)
    (he : ∃ e, Peak θ e) (he' : ∃ e, Peak θ' e) (i : ℤ) :
    dial θ (j+i)-dial θ j = ratio θ (j+pivot θ') (pivot θ) * dial θ' i := by
  have hh := ht.convert (hr.peak (pivot_peak he')) (pivot_peak he)
  unfold dial
  rw [hh (j+i),hh j,← mul_sub,hr.lengthAt]

theorem Slope.translate (hs : Slope τ b) (j : ℤ) :
    Tendsto (fun n : ℕ => (τ (j+n)-τ j)/(n:ℝ)) atTop (𝓝 b) := by
  have ht : Tendsto (fun n : ℕ => j+(n:ℤ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k-j).toNat] with n hn
    omega
  have hu := hs.two_sided.comp (ht.mono_right atTop_le_cofinite)
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hv := (hu.mul ((hz.const_mul (j:ℝ)).add_const 1)).sub (hz.const_mul (τ j))
  rw [mul_zero,mul_zero,zero_add,mul_one,sub_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (j:ℝ)+n ≠ 0 := by exact_mod_cast hn'.ne'
  simp only [Function.comp_apply,Int.cast_add,Int.cast_natCast]
  field_simp

theorem clockSpeed_of_slope (h : Slope (dial θ) b) : clockSpeed θ = b := h.1.limsup_eq

theorem Rotated.clock (hr : Rotated θ θ' j) (ht : Observes θ t)
    (he : ∃ e, Peak θ e) (he' : ∃ e, Peak θ' e)
    (hb : 0 < clockSpeed θ) (hs : Slope (dial θ) (clockSpeed θ))
    (hs' : Slope (dial θ') (clockSpeed θ')) (i : ℤ) :
    clock θ' i = clock θ (j+i)-clock θ j := by
  let r := ratio θ (j+pivot θ') (pivot θ)
  have hm : clockSpeed θ = r*clockSpeed θ' := by
    apply tendsto_nhds_unique (hs.translate j)
    apply (hs'.1.const_mul r).congr'
    filter_upwards with n
    rw [hr.difference ht he he', avg, show dial θ' 0 = 0 by exact lengthAt_zero ..,
      sub_zero,← mul_div_assoc]
  unfold Rank.clock
  rw [← sub_div,hr.difference ht he he',hm]
  exact (mul_div_mul_left _ _ (left_ne_zero_of_mul (hm ▸ hb.ne'))).symm

theorem MeasurableRatios.clockSpeed {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ratios}
    (h : MeasurableRatios R) : Measurable (fun ω => clockSpeed (R ω)) :=
  Measurable.limsup (f:=fun n ω => avg (Rank.dial (R ω)) n)
    (fun n => ((h.dial n).sub (h.dial 0)).div measurable_const)

theorem MeasurableRatios.clock {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ratios}
    (h : MeasurableRatios R) (i : ℤ) : Measurable (fun ω => clock (R ω) i) :=
  (h.dial i).div h.clockSpeed

end Directions.BandGap.Lift.Rank
