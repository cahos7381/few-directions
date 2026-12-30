module

public import Addenda.Asymptotics.Escape28Scale
public import Directions.Rotation.Kinetic27Lower
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The quadratic disk and a uniform directional budget in slope coordinates
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

abbrev Plane := ℝ × ℝ

def budget : ℝ := 83/50

theorem budget_pos : 0 < budget := by norm_num [budget]

def cost (s : ℝ) := (budget/π)*(1+s^2)⁻¹

theorem cost_pos (s : ℝ) : 0 < cost s := by have := budget_pos; unfold cost; positivity

def angles : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (cost s)

theorem cost_cont : Continuous cost := by
  unfold cost
  exact continuous_const.mul ((continuous_const.add (continuous_id'.pow 2)).inv₀
    fun x => by dsimp; positivity)

instance finite_angles : IsFiniteMeasure angles :=
  isFiniteMeasure_withDensity_ofReal (integrable_inv_one_add_sq.const_mul (budget/π)).hasFiniteIntegral

theorem angles_ac : angles ≪ volume := withDensity_absolutelyContinuous _ _

theorem angle_real {X : Set ℝ} (hx : MeasurableSet X) :
    angles.real X = ∫ s in X, cost s := by
  unfold angles
  rw [withDensity_real_apply_eq_integral cost_cont.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun _ _ => ENNReal.ofReal_lt_top) hx.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (cost_pos _).le]

theorem angle_mass : mass angles = 83/50 := by
  rw [mass,angle_real MeasurableSet.univ,setIntegral_univ]
  unfold cost budget
  rw [integral_const_mul,integral_univ_inv_one_add_sq,div_mul_cancel₀ _ pi_ne_zero]

theorem angle_cdf (s : ℝ) : lineCDF angles s = budget/π*(arctan s+π/2) := by
  rw [lineCDF,angle_real measurableSet_Iic]
  unfold cost
  rw [integral_const_mul,integral_Iic_inv_one_add_sq]

theorem angle_density (s : ℝ) : DensityAt angles s (cost s) := by
  rw [DensityAt,funext angle_cdf]
  simpa only [cost,one_div] using ((hasDerivAt_arctan s).add_const (π/2)).const_mul (budget/π)

theorem cost_ae : ∀ᵐ s : ℝ, lineDensity angles s = cost s :=
  (lineDensity_ae angles).mono fun s hs => hs.unique (angle_density s)

def disk (a : ℝ) : Set Plane := {p | p.1^2+(p.2+a)^2 ≤ 1}

def weight (a : ℝ) (p : Plane) : ℝ :=
  if p.1^2+(p.2+a)^2 ≤ 1 then 2/π*(p.1^2+(p.2+a)^2) else 0

theorem disk_meas (a : ℝ) : MeasurableSet (disk a) :=
  measurableSet_le (by fun_prop) measurable_const

theorem weight_meas (a : ℝ) : Measurable (weight a) :=
  Measurable.ite (disk_meas a) (by fun_prop) measurable_const

theorem weight_nonneg (a : ℝ) (p : Plane) : 0 ≤ weight a p := by
  unfold weight
  split <;> positivity

theorem weight_bound (a : ℝ) (p : Plane) : weight a p ≤ 2/π := by
  unfold weight
  split
  · exact mul_le_of_le_one_right (by positivity) (by assumption)
  · positivity

def ink (a : ℝ) (p : Plane) := ENNReal.ofReal (weight a p)

theorem ink_meas (a : ℝ) : Measurable (ink a) := (weight_meas a).ennreal_ofReal

def plane (a : ℝ) : Measure Plane := volume.withDensity (ink a)

theorem planar_ac (a : ℝ) : plane a ≪ volume := withDensity_absolutelyContinuous _ _

theorem on_disk (a : ℝ) : ∀ᵐ p ∂plane a, p ∈ disk a := by
  rw [ae_iff]
  change plane a (disk a)ᶜ = 0
  rw [plane,withDensity_apply _ (disk_meas _).compl]
  apply (lintegral_eq_zero_iff (ink_meas _)).mpr
  filter_upwards [ae_restrict_mem (disk_meas a).compl] with p hp
  change ¬ p.1^2+(p.2+a)^2 ≤ 1 at hp
  simp [ink,weight,hp]

def row (a s b : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ink a (x,b+s*x)

end Directions.BandGap.Escape28.Radial
