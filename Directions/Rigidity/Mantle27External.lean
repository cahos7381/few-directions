module

public import Directions.Rigidity.Mantle27Field

/-!
# External field at a prescribed projected density
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {R M T L B : ℝ} {ν σ τ : Measure ℝ} [IsFiniteMeasure ν]
    [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {f r V ρ H : ℝ → ℝ} {N : Set ℝ}

/-- Uniform logarithmic integrability of the real cap. -/
def LogBound (ν : Measure ℝ) (L : ℝ) : Prop :=
  ∀ᵐ x ∂ν, Integrable (logPair x) ν ∧ (∫ y, ‖logPair x y‖ ∂ν) ≤ L

theorem LogBound.joint (hk : LogBound ν L) :
    Integrable (Function.uncurry logPair) (ν.prod ν) := by
  have hm : Measurable (Function.uncurry logPair) :=
    Real.measurable_log.comp (measurable_fst.sub measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hk.mono fun _ hx => hx.1,?_⟩
  apply Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable L
  filter_upwards [hk] with x hx
  change ‖∫ y, ‖logPair x y‖ ∂ν‖ ≤ L
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hx.2

omit [IsFiniteMeasure ν] in
theorem LogBound.control (hk : LogBound ν L) (hf : Fraction ν f) :
    ∀ᵐ x ∂ν, ‖potential ν logPair f x‖ ≤ L := by
  filter_upwards [hk] with x hx
  have hi := hx.1.mul_bdd hf.measurable.aestronglyMeasurable hf.box.bound
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans ?_ hx.2
  apply integral_mono_ae hi.norm hx.1.norm
  filter_upwards [hf.box.bound] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

omit [IsFiniteMeasure ν] in
theorem LogBound.marginal (hk : LogBound ν L) (hf : Fraction ν f)
    (hv : ∀ᵐ x ∂ν, ‖V x‖ ≤ B) :
    ∀ᵐ x ∂ν, ‖marginal ν logPair V f x‖ ≤ 2*L+B := by
  filter_upwards [hk.control hf,hv] with x hx hy
  apply (norm_add_le _ _).trans
  rw [norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos zero_lt_two]
  exact add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two) hy

/-- Conditions on the prescribed external field relative to the target fraction. -/
structure Fits (R : ℝ) (ν τ : Measure ℝ) (r V H : ℝ → ℝ) : Prop where
  measurable : Measurable V
  bounded : ∃ B : ℝ, ∀ᵐ x ∂ν, ‖V x‖ ≤ B
  ac : ∀ᵐ x ∂ν, Integrable (fun y => Real.log (x-y) * H y) (intervalCap R)
  singular : ∀ᵐ x ∂ν, Integrable (fun y => Real.log (x-y)) τ
  eq : ∀ᵐ x ∂ν, V x = 2 * logPotential ν r x +
    (logPotential (intervalCap R) H x + logPotential τ 1 x)

def externalField (R : ℝ) (p : Polynomial ℝ) (V : ℝ → ℝ) (x : ℝ) := polyField R p x - V x

omit [IsFiniteMeasure ν] [IsFiniteMeasure τ] in
theorem Fits.external (hv : Fits R ν τ r V H) (p : Polynomial ℝ)
    (ht : T < R) (hb : ∀ᵐ x ∂ν, |x| ≤ T) :
    Measurable (externalField R p V) ∧ ∃ C : ℝ, ∀ᵐ x ∂ν, ‖externalField R p V x‖ ≤ C := by
  obtain ⟨C,hc⟩ := polyField_bound p ht
  obtain ⟨B,hb'⟩ := hv.bounded
  refine ⟨(polyField_measurable R p).sub hv.measurable,C+B,?_⟩
  filter_upwards [hb,hb'] with x hx hx'
  exact (norm_sub_le _ _).trans (add_le_add (hc x hx) hx')

omit [IsFiniteMeasure ν] [IsFiniteMeasure τ] in
theorem Fits.error (hv : Fits R ν τ r V H) (hdata : FieldData R M H τ N)
    (p : Polynomial ℝ) (hR : 0 ≤ R) :
    ∀ᵐ x ∂ν, 2 * logPotential ν r x + externalField R p V x =
      logPotential (intervalCap R + τ) (fieldError p H N) x + 0 := by
  filter_upwards [hv.ac,hv.singular,hv.eq] with x h₁ h₂ hx
  rw [hdata.error_field hR p x h₁ h₂,externalField,hx]
  ring

end Directions.Mantle
