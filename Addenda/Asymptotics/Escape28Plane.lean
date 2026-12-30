module

public import Addenda.Asymptotics.Escape28Row

/-!
# A bounded disk law and slice tests in the original slope coordinates
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic

variable {s a b r W d : ℝ} {X : Set ℝ} {p q : Plane}

theorem disk_x (hp : p ∈ disk a) : |p.1| ≤ 1 := by
  change p.1^2+(p.2+a)^2 ≤ 1 at hp
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p.2+a)],by nlinarith [sq_nonneg (p.2+a)]⟩

theorem disk_y (hp : p ∈ disk a) : |p.2+a| ≤ 1 := by
  change p.1^2+(p.2+a)^2 ≤ 1 at hp
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg p.1],by nlinarith [sq_nonneg p.1]⟩

theorem horizontal (a : ℝ) : HorizontalBound (plane a) 1 :=
  (on_disk _).mono fun _ hp => disk_x hp

theorem vertical : ∀ᵐ p ∂plane 0, |p.2| ≤ 1 :=
  (on_disk _).mono fun _ hp => by simpa only [add_zero] using disk_y hp

theorem disk_le (a : ℝ) : plane a ≤ ENNReal.ofReal (2/π) • volume := by
  apply Measure.le_iff.mpr
  intro X hx
  rw [plane,withDensity_apply _ hx,smul_apply,smul_eq_mul]
  apply le_trans (b := ∫⁻ _ in X, ENNReal.ofReal (2/π))
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (weight_bound a x)
  rw [setLIntegral_const]

instance finite_plane (a : ℝ) : IsFiniteMeasure (plane a) := by
  let T := Icc ((-1,-1-a) : Plane) (1,1-a)
  have he : ∀ᵐ p ∂plane a, p ∈ T := by
    filter_upwards [on_disk a] with p hp
    have hx := abs_le.mp (disk_x hp)
    have hy := abs_le.mp (disk_y hp)
    exact ⟨⟨hx.1,by dsimp; linarith [hy.1]⟩,⟨hx.2,by dsimp; linarith [hy.2]⟩⟩
  constructor
  rw [← measure_congr (show T =ᵐ[plane a] univ from he.mono fun _ h => iff_true_intro h)]
  apply lt_of_le_of_lt (disk_le a T)
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.measure_lt_top)

theorem shifted_plane (a : ℝ) : lowered (plane 0) a = plane a := by
  ext X hx
  let f := fun p : Plane => (p.1,p.2-a)
  have hm : Measurable f := by unfold f; fun_prop
  rw [lowered,Measure.map_apply hm hx,plane,plane,withDensity_apply _ (hm hx),
    withDensity_apply _ hx,← lintegral_indicator (hm hx),← lintegral_indicator hx,
    Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ (((ink_meas _).indicator (hm hx)).aemeasurable),
    lintegral_prod _ (((ink_meas _).indicator hx).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← lintegral_add_right_eq_self (fun y : ℝ => X.indicator (ink a) (x,y)) (-a)]
  apply lintegral_congr
  intro y
  let p := (x,y)
  have he : (x,y + -a) = f p := by simp [f,sub_eq_add_neg,p]
  have hi : ink a (f p) = ink 0 p := by simp [ink,weight,f]
  rw [he]
  by_cases h : f p ∈ X
  · rw [indicator_of_mem h,indicator_of_mem (show p ∈ f ⁻¹' X from h),hi]
  rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ f ⁻¹' X from h)]

instance finite_row (a s b : ℝ) : IsFiniteMeasure (row a s b) := by
  rcases le_or_gt (widthSq a s b) 0 with hh|hh
  · rw [row_empty hh]; infer_instance
  rw [row_eq hh]
  unfold push
  infer_instance

theorem row_cost (hW : 0 < widthSq a s b) :
    (multiple a s b : ℝ)*width a s b*(83/50/(2*widthSq a s b)) = cost s := by
  change width a s b * (2/π) * width a s b * _ = _
  have he := (row_normal hW).2
  unfold cost budget
  field_simp
  nlinarith

theorem row_tests (a s b : ℝ) : RationalTests (cost s) (row a s b) := by
  rcases le_or_gt (widthSq a s b) 0 with hh|hh
  · rw [row_empty hh]
    intro x y u v hd q hq
    simp only [Measure.restrict_zero,show mass 0 = 0 by simp [mass],add_zero,mul_zero]
    exact pass_zero ..
  rw [row_eq hh]
  exact shifted ⟨hh,width_le ..⟩ (row_normal hh).1 (row_cost hh).le _

end Directions.BandGap.Escape28.Radial
