module

public import Directions.Rigidity.Mantle27Feature
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Strictness of logarithmic energy for projected measures
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}
variable {S : Set ℂ} {v w : C(ℂ,ℝ)}

variable {f g : X → ℝ}

theorem GramZero.continuous (hz : GramZero μ u d) (hd : Box μ d)
    (hu : Measurable u) (hs : IsCompact S) (hb : ∀ᵐ x ∂μ, u x ∈ S) (v : C(ℂ,ℝ)) :
    (∫ x, v (u x) * d x ∂μ) = 0 := by
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_lt_add
  intro ε he
  have hp : 0 < μ.real univ + 1 := by positivity
  obtain ⟨w,hw,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    feature_separates v hs (div_pos he hp)
  have he₀ := feature_zeroTest hu hs hb hw d hd hz
  rw [← sub_zero (∫ x, v (u x)*d x ∂μ),← he₀,← integral_sub
    (hd.integrable_prod (compact_test_integrable hu hs hb v))
    (hd.integrable_prod (compact_test_integrable hu hs hb w)),he₀,zero_add]
  have hx : ∀ᵐ x ∂μ, ‖v (u x)*d x-w (u x)*d x‖ ≤ ε / (μ.real univ+1) := by
    filter_upwards [hb,hd.bound] with x hx hd'
    rw [← sub_mul,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd').trans (h _ hx).le
  apply (norm_integral_le_of_norm_le_const hx).trans_lt
  exact (mul_lt_mul_of_pos_left (lt_add_one (μ.real univ)) (div_pos he hp)).trans_eq
    (div_mul_cancel₀ ε hp.ne')

def partMeasure (μ : Measure X) (f : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

omit [IsFiniteMeasure μ] in
theorem Fraction.part_le (hf : Fraction μ f) : partMeasure μ f ≤ μ := by
  apply le_trans _ withDensity_one.le
  apply withDensity_mono
  filter_upwards [hf.valid] with x hx
  exact ENNReal.ofReal_le_one.mpr hx.2

omit [IsFiniteMeasure μ] in
theorem Fraction.part_integral (hf : Fraction μ f) (w : X → ℝ) :
    (∫ x, w x ∂partMeasure μ f) = ∫ x, w x * f x ∂μ := by
  rw [partMeasure,integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with x hx
  rw [smul_eq_mul,ENNReal.toReal_ofReal hx,mul_comm]

theorem Fraction.part_injective (hf : Fraction μ f) (hg : Fraction μ g)
    (h : partMeasure μ f = partMeasure μ g) : f =ᵐ[μ] g := by
  have hi : IsFiniteMeasure (partMeasure μ f) := isFiniteMeasure_of_le μ hf.part_le
  have ht : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ := by
    have hh := measure_ne_top (partMeasure μ f) univ
    rwa [partMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have he := (withDensity_eq_iff hf.measurable.ennreal_ofReal.aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable ht).mp h
  filter_upwards [he,hf.nonneg,hg.nonneg] with x hx h₁ h₂
  simpa only [ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂] using congrArg ENNReal.toReal hx

theorem GramZero.projected (hz : GramZero μ u (fun x => g x-f x))
    (hf : Fraction μ f) (hg : Fraction μ g) (hu : Measurable u)
    (hs : IsCompact S) (hb : ∀ᵐ x ∂μ, u x ∈ S) :
    (partMeasure μ f).map u = (partMeasure μ g).map u := by
  have : IsFiniteMeasure (partMeasure μ f) := isFiniteMeasure_of_le μ hf.part_le
  have : IsFiniteMeasure (partMeasure μ g) := isFiniteMeasure_of_le μ hg.part_le
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro w
  let v : C(ℂ,ℝ) := ⟨w,w.continuous⟩
  have hh := hz.continuous (hf.diff hg) hu hs hb v
  have hi := compact_test_integrable hu hs hb v
  simp only [mul_sub,integral_sub (hg.box.integrable_prod hi)
    (hf.box.integrable_prod hi),sub_eq_zero] at hh
  rw [integral_map hu.aemeasurable w.continuous.measurable.aestronglyMeasurable,
    integral_map hu.aemeasurable w.continuous.measurable.aestronglyMeasurable,
    hf.part_integral,hg.part_integral]
  exact hh.symm

end Directions.Mantle
