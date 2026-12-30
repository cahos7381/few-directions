module

public import Addenda.Asymptotics.Escape28Project

/-!
# Viewing the quadratic disk from any point

The slope distribution is the first absolute moment along the projected row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic

variable {s a b r x W d : ℝ} {X : Set ℝ} {p q : Plane}

theorem row_bound (a s b : ℝ) : ∀ᵐ x ∂row a s b, |x| ≤ 1 := by
  have hm : Measurable (fun x => ink a (x,b+s*x)) :=
    (ink_meas _).comp (show Measurable (fun x : ℝ => (x,b+s*x)) by fun_prop)
  apply (ae_withDensity_iff hm).mpr
  refine Eventually.of_forall fun x hx => disk_x (p := (x,b+s*x)) (a := a) ?_
  by_contra h
  change ¬ x^2+(b+s*x+a)^2 ≤ 1 at h
  simp [ink,weight,h] at hx

theorem row_moment (a s b u : ℝ) :
    ENNReal.ofReal (Slab.value (row a s b) u) =
      ∫⁻ x, ENNReal.ofReal |x-u| * ink a (x,b+s*x) := by
  have h : Slab.Bounded (row a s b) := by
    filter_upwards [row_bound a s b] with x hx
    exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  have hm : Measurable (fun x => ink a (x,b+s*x)) :=
    (ink_meas _).comp (show Measurable (fun x : ℝ => (x,b+s*x)) by fun_prop)
  rw [Slab.value,ofReal_integral_eq_lintegral_ofReal (dist_integrable h _)
    (Eventually.of_forall (fun _ => abs_nonneg _)),row,
    lintegral_withDensity_eq_lintegral_mul volume hm (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,abs_sub_comm,mul_comm]

theorem slope_meas (p : Plane) : Measurable (slopeOf p) := by unfold slopeOf; fun_prop

theorem angular (p : Plane) (a : ℝ) :
    (plane a).map (slopeOf p) = volume.withDensity
      (fun s => ENNReal.ofReal (Slab.value (row a s (intercept s p)) p.1)) := by
  ext X hx
  let U := slopeOf p ⁻¹' X
  have hu : MeasurableSet U := (slope_meas p) hx
  rw [Measure.map_apply (slope_meas p) hx,plane,withDensity_apply _ hu,
    ← lintegral_indicator hu,Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (((ink_meas _).indicator hu).aemeasurable),withDensity_apply _ hx]
  simp_rw [row_moment]
  have hf : Measurable (fun z : Plane => ENNReal.ofReal |z.2-p.1| * ink a
      (z.2,intercept z.1 p+z.1*z.2)) := by
    exact Measurable.mul (by fun_prop) ((ink_meas _).comp (by unfold intercept; fun_prop))
  rw [lintegral_lintegral_swap (μ := volume.restrict X) (ν := volume)
    (f := fun s x => ENNReal.ofReal |x-p.1| * ink a (x,intercept s p+s*x)) hf.aemeasurable]
  have hn : ∀ᵐ x : ℝ, x ≠ p.1 := by simp [ae_iff]
  apply lintegral_congr_ae
  filter_upwards [hn] with x hx'
  have he := sub_ne_zero.mpr hx'
  have hm : Measurable (fun y : ℝ => U.indicator (ink a) (x,y)) :=
    ((ink_meas a).indicator hu).comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop)
  rw [change_variable _ hm he p.2,← lintegral_indicator hx]
  apply lintegral_congr
  intro s
  have hs : slopeOf p (x,(x-p.1)*s+p.2) = s := by
    unfold slopeOf
    simp only [add_sub_cancel_right]
    exact mul_div_cancel_left₀ _ he
  have hI : (x,(x-p.1)*s+p.2) ∈ U ↔ s ∈ X := by unfold U; rw [mem_preimage,hs]
  by_cases h : s ∈ X
  · rw [indicator_of_mem (hI.mpr h),indicator_of_mem h]
    rw [show (x-p.1)*s+p.2 = intercept s p+s*x by unfold intercept; ring]
  rw [indicator_of_notMem (mt hI.mp h),indicator_of_notMem h,mul_zero]

theorem active_row (hp : p ∈ disk a) (s : ℝ) :
    (1+s^2)*(p.1-centre a s (intercept s p))^2 ≤ widthSq a s (intercept s p) := by
  have he := row_coord a s (intercept s p) p.1
  rw [show intercept s p+s*p.1 = p.2 by unfold intercept; ring] at he
  change p.1^2+(p.2+a)^2 ≤ 1 at hp
  linarith

theorem moment_bound (hp : p ∈ disk a) (s : ℝ) :
    Slab.value (row a s (intercept s p)) p.1 ≤ cost s := by
  let b := intercept s p
  rcases le_or_gt (widthSq a s b) 0 with hW|hW
  · rw [row_empty hW]
    simpa only [Slab.value,integral_zero_measure] using (cost_pos s).le
  obtain ⟨hr,he⟩ := row_normal hW
  have h₁ := active_row hp s
  have hu : (p.1-centre a s b)^2 ≤ (width a s b)^2 :=
    le_of_mul_le_mul_left (h₁.trans_eq he.symm) (by positivity)
  let t := (p.1-centre a s b)/width a s b+1
  have ht : t ∈ Icc (0:ℝ) 2 := by
    have hv := (sq_le_sq₀ (abs_nonneg (p.1-centre a s b)) hr.le).mp (by rwa [sq_abs])
    have h₀ := (div_le_one hr).mpr (abs_le.mp hv).2
    have h₂ := (le_div_iff₀ hr).mpr (show (-1)*width a s b ≤ p.1-centre a s b by
      linarith [(abs_le.mp hv).1])
    unfold t
    exact ⟨by linarith,by linarith⟩
  have hx : p.1 = width a s b*t+(centre a s b-width a s b) := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hr.ne']
    ring
  have hw : widthSq a s b ∈ Icc (0:ℝ) 1 := ⟨hW.le,width_le ..⟩
  have hv := G_center hw ht.1 (show t ≤ 2-0 by linarith [ht.2])
  have hz : G (widthSq a s b) 0 = 2*H (widthSq a s b) 1 := by unfold G pot H A; ring
  rw [row_eq hW,hx,push_value _ hr.le,chord_value hw ht,← row_cost hW]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (NNReal.coe_nonneg _) hr.le)
  rw [le_div_iff₀ (by positivity)]
  rw [hz] at hv
  linarith only [observer (W := widthSq a s b),mul_le_mul_of_nonneg_right hv hW.le]

theorem observation (a : ℝ) : ObservationBound (plane a) angles := by
  filter_upwards [on_disk a] with p hp
  intro X hx
  apply ENNReal.toReal_mono (measure_ne_top angles X)
  apply le_trans (measure_mono (show observed p X ⊆ slopeOf p ⁻¹' X from fun _ h => h.2))
  rw [← Measure.map_apply (slope_meas _) hx,angular,angles,withDensity_apply _ hx,withDensity_apply _ hx]
  exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (moment_bound hp s)

end Directions.BandGap.Escape28.Radial
