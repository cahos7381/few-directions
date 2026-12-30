/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPoint
/-!
# Joint continuity of the affine action at nonzero multipliers
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

attribute [local instance] pointMetric pointMeasurable pointBorel
variable {E X : Type*} [NormedField E] [ProperSpace E]

def pointAffine (a b : E) : OnePoint E → OnePoint E := OnePoint.map (fun x => a*x+b)

omit [ProperSpace E] in
theorem continuousAt_unpoint {z : OnePoint E} (h : z ≠ OnePoint.infty) :
    ContinuousAt (unpoint : OnePoint E → E) z := by
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
  exact OnePoint.continuousAt_coe.mpr continuousAt_id

theorem point_outside (M : ℝ) :
    ∀ᶠ z : OnePoint E in 𝓝 OnePoint.infty, ∀ x : E, z = OnePoint.some x → M < ‖x‖ := by
  have h : (OnePoint.some '' Metric.closedBall (0:E) M)ᶜ ∈ 𝓝 OnePoint.infty :=
    (OnePoint.isOpen_compl_image_coe.mpr
      ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩).mem_nhds
      OnePoint.infty_notMem_image_coe
  filter_upwards [h] with z hz x hx
  exact lt_of_not_ge (fun he => hz ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using he,
    hx.symm⟩)

omit [ProperSpace E] in
theorem tendsto_point_of_large {α : Type*} {l : Filter α} {f : α → OnePoint E}
    (h : ∀ M : ℝ, ∀ᶠ x in l, ∀ y : E, f x = OnePoint.some y → M < ‖y‖) :
    Tendsto f l (𝓝 OnePoint.infty) := by
  apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨M,_,hm⟩ := hK.2.isBounded.exists_pos_norm_le
  filter_upwards [h M] with x hx
  by_cases he : f x = OnePoint.infty
  · exact Or.inr he
  obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp he
  exact Or.inl ⟨y,fun h' => (hx y hy.symm).not_ge (hm y h'),hy⟩

theorem continuousAt_pointAffine [TopologicalSpace X]
    {a b : X → E} {z : X → OnePoint E} {x : X} (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (hz : ContinuousAt z x) (hne : a x ≠ 0) :
    ContinuousAt (fun t => pointAffine (a t) (b t) (z t)) x := by
  by_cases h : z x = OnePoint.infty
  · rw [ContinuousAt,show pointAffine (a x) (b x) (z x) = OnePoint.infty by rw [h]; rfl]
    have h₀ : 0 < ‖a x‖/2 := half_pos (norm_pos_iff.mpr hne)
    have ha' := ha.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hne)))
    have hb' := hb.norm.eventually (gt_mem_nhds (lt_add_one ‖b x‖))
    have hz' : Tendsto z (𝓝 x) (𝓝 OnePoint.infty) := by rw [← h]; exact hz
    apply tendsto_point_of_large
    intro M
    filter_upwards [ha',hb',hz'.eventually
      (point_outside ((M+(‖b x‖+1))/(‖a x‖/2)))] with t hat hbt hzt y hy
    by_cases he : z t = OnePoint.infty
    · rw [he] at hy
      exact False.elim (OnePoint.infty_ne_coe _ hy)
    obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.mp he
    rw [← hu,pointAffine,OnePoint.map_some,OnePoint.some_eq_iff] at hy
    subst y
    have hmul := (div_lt_iff₀ h₀).mp (hzt u hu.symm)
    have hmul' := mul_le_mul_of_nonneg_left (le_of_lt hat) (norm_nonneg u)
    have hle := norm_sub_le (a t*u+b t) (b t)
    rw [add_sub_cancel_right,norm_mul] at hle
    change ‖b t‖ < ‖b x‖+1 at hbt
    nlinarith only [hmul,hmul',hle,hbt]
  have hc := OnePoint.continuous_coe.continuousAt.comp
    ((ha.mul ((continuousAt_unpoint h).comp hz)).add hb)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hz.eventually_ne h] with t ht
  change pointAffine (a t) (b t) (z t) = OnePoint.some (a t * unpoint (z t) + b t)
  exact congrArg (pointAffine (a t) (b t)) (point_unpoint ht).symm

theorem continuous_pointAffine [TopologicalSpace X]
    {a b : X → E} {z : X → OnePoint E} (ha : Continuous a)
    (hb : Continuous b) (hz : Continuous z) (hne : ∀ x, a x ≠ 0) :
    Continuous (fun t => pointAffine (a t) (b t) (z t)) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pointAffine ha.continuousAt hb.continuousAt hz.continuousAt (hne x)

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_pointAffine [MeasurableSpace X]
    {a b : X → E} {z : X → OnePoint E} (ha : Measurable a)
    (hb : Measurable b) (hz : Measurable z) :
    Measurable (fun t => pointAffine (a t) (b t) (z t)) := by
  classical
  have he (t : X) : pointAffine (a t) (b t) (z t) = if z t = OnePoint.infty
      then OnePoint.infty else OnePoint.some (a t * unpoint (z t) + b t) := by
    split
    · next h => rw [h]; rfl
    next h => exact congrArg (pointAffine (a t) (b t)) (point_unpoint h).symm
  simp_rw [he]
  exact Measurable.ite (measurableSet_eq_fun hz measurable_const) measurable_const
    (OnePoint.continuous_coe.measurable.comp ((ha.mul (measurable_unpoint.comp hz)).add hb))

end Directions.BandGap.Lift
