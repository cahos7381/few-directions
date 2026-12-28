module

public import Directions.Rigidity.Mantle27Decompose

/-!
# The target and background potentials of two projected pieces
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ω ν : Measure ℝ} {L r ε : ℝ}

/-- The field measure at the desired fraction. Here `ν` is the projected mask
and `ω` is the part retained in the first denominator outside that mask. -/
abbrev target (ω ν : Measure ℝ) (r : ℝ) :=
  ω + (2 * (1-r)).toNNReal • ν

theorem target_coe (hr : r ∈ Icc (0:ℝ) 1) :
    ((2 * (1-r)).toNNReal : ℝ) = 2 * (1-r) :=
  Real.coe_toNNReal _ (mul_nonneg zero_le_two (sub_nonneg.mpr hr.2))

theorem mask_sub (ω ν : Measure ℝ) : ν ≤ ω + ν := Measure.le_add_left le_rfl

theorem target_ac (ω ν : Measure ℝ) (r : ℝ) : target ω ν r ≪ ω + ν := by
  have h : (2 * (1-r)).toNNReal • ν ≪ ν := by
    intro s hs
    rw [smul_apply,hs,smul_zero]
  exact Measure.AbsolutelyContinuous.rfl.add h

theorem NullBound.mask (h : NullBound (ω+ν) ε) [IsFiniteMeasure ω] [IsFiniteMeasure ν] :
    NullBound ν ε := by
  intro N hn he
  exact (ENNReal.toReal_mono (measure_ne_top (ω+ν) N)
    (mask_sub ω ν N)).trans (h N hn he)

theorem target_size [IsFiniteMeasure ω] [IsFiniteMeasure ν] (hr : r ∈ Icc (0:ℝ) 1)
    (N : Set ℝ) :
    (target ω ν r).real N = ω.real N + 2*(1-r) * ν.real N := by
  rw [target,measureReal_add_apply,measureReal_nnreal_smul_apply,target_coe hr]

theorem NullBound.target [IsFiniteMeasure ω] [IsFiniteMeasure ν]
    (h : NullBound (ω+ν) ε) (hr : r ∈ Icc (0:ℝ) 1) :
    NullBound (target ω ν r) (2*ε) := by
  intro N hn he
  have h₀ := h N hn he
  rw [measureReal_add_apply] at h₀
  rw [target_size hr]
  linarith only [h₀,measureReal_nonneg (μ := ω) (s := N),
    mul_nonneg hr.1 (measureReal_nonneg (μ := ν) (s := N))]

/-- The full field at zero density, before the chosen holomorphic correction. -/
def background (ω ν : Measure ℝ) (x : ℝ) :=
  logPotential ω 1 x + 2 * logPotential ν 1 x

theorem background_measurable (ω ν : Measure ℝ) [IsFiniteMeasure ω]
    [IsFiniteMeasure ν] : Measurable (background ω ν) :=
  (logPotential_measurable ω measurable_const).add
    ((logPotential_measurable ν measurable_const).const_mul 2)

theorem LogBound.mask (hk : LogBound (ω+ν) L) : LogBound ν L := by
  have h := hk.filter_mono (Measure.absolutelyContinuous_of_le (mask_sub ω ν)).ae_le
  filter_upwards [h] with x hx
  exact ⟨hx.1.mono_measure (mask_sub ω ν),
    (integral_mono_measure (mask_sub ω ν) (ae_of_all _ fun _ => norm_nonneg _)
      hx.1.norm).trans hx.2⟩

theorem LogBound.background (hk : LogBound (ω+ν) L) :
    ∀ᵐ x ∂ν, ‖background ω ν x‖ ≤ L + 2*L := by
  have h := hk.filter_mono (Measure.absolutelyContinuous_of_le (mask_sub ω ν)).ae_le
  filter_upwards [h] with x hx
  have h₀ (μ : Measure ℝ) (hm : μ ≤ ω + ν) : ‖logPotential μ 1 x‖ ≤ L := by
    simp only [logPotential,Pi.one_apply,mul_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact (integral_mono_measure hm (ae_of_all _ fun _ => norm_nonneg _) hx.1.norm).trans hx.2
  apply (norm_add_le _ _).trans
  rw [norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos zero_lt_two]
  exact add_le_add (h₀ _ (Measure.le_add_right le_rfl))
    (mul_le_mul_of_nonneg_left (h₀ _ (mask_sub ω ν)) zero_le_two)

theorem target_identity {x : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (h : Integrable (logPair x) (ω+ν)) :
    Integrable (logPair x) (target ω ν r) ∧
    background ω ν x = 2 * logPotential ν (fun _ => r) x +
      ∫ y, logPair x y ∂target ω ν r := by
  obtain ⟨iω,iν⟩ := integrable_add_measure.mp h
  refine ⟨iω.add_measure iν.smul_measure_nnreal,?_⟩
  rw [target,integral_add_measure iω iν.smul_measure_nnreal,integral_smul_nnreal_measure,
    NNReal.smul_def,smul_eq_mul,target_coe hr]
  simp only [background,logPotential,Pi.one_apply,mul_one,integral_mul_const,logPair]
  ring

theorem target_fits [IsFiniteMeasure ω] [IsFiniteMeasure ν] (R : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) (hk : LogBound (ω+ν) L) :
    Fits R ν ((target ω ν r).singularPart (intervalCap R))
      (fun _ => r) (background ω ν) (realDensity (target ω ν r) (intervalCap R)) := by
  have h := hk.filter_mono (Measure.absolutelyContinuous_of_le (mask_sub ω ν)).ae_le
  refine ⟨background_measurable _ _,⟨L+2*L,hk.background⟩,?_,?_,?_⟩
  · filter_upwards [h] with x hx
    exact (realDensity_integral (target_identity hr hx.1).1 (intervalCap R)).1
  · filter_upwards [h] with x hx
    exact (target_identity hr hx.1).1.mono_measure (Measure.singularPart_le _ _)
  filter_upwards [h] with x hx
  obtain ⟨hi,he⟩ := target_identity hr hx.1
  rw [he,(realDensity_integral hi (intervalCap R)).2]
  simp only [logPotential,Pi.one_apply,mul_one,logPair]

end Directions.Mantle
