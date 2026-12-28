module

public import Directions.Rigidity.JamisonChargedCut
public import Directions.Reduction.JamisonCubicCenter
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Recovering a capped density from a limit of marked points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}


theorem part_mark (μ : Measure ℂ) (h : MeasurableSet W) :
    partMeasure μ (mark W) = μ.restrict W := by
  have he : (fun x => ENNReal.ofReal (mark W x)) =
      W.indicator (fun _ => (1:ENNReal)) := by
    funext x
    by_cases hx : x∈W <;> simp [mark,hx]
  rw [partMeasure,he,withDensity_indicator h]
  exact withDensity_one

theorem part_set (hf : Fraction μ f) (hw : MeasurableSet W) :
    (partMeasure μ f).real W = ∫ x in W, f x ∂μ := by
  rw [← integral_indicator_one hw,hf.part_integral,← integral_indicator hw]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by by_cases hx : x∈W <;> simp [hx])

theorem part_mass (hf : Fraction μ f) :
    (partMeasure μ f).real univ = ∫ x, f x ∂μ := by
  rw [part_set hf MeasurableSet.univ,Measure.restrict_univ]

variable [IsFiniteMeasure μ]

theorem part_le (hf : Fraction μ f) (hg : Fraction μ g)
    (h : partMeasure μ f ≤ partMeasure μ g) : f ≤ᵐ[μ] g := by
  have := isFiniteMeasure_of_le _ hg.part_le
  refine ae_le_of_forall_setIntegral_le hf.integrable hg.integrable fun s hs _ => ?_
  rw [← part_set hf hs,← part_set hg hs]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h s)

theorem part_exists (h : ν ≤ μ) :
    ∃ f, Fraction μ f ∧ partMeasure μ f = ν := by
  have := isFiniteMeasure_of_le _ h
  refine ⟨_,fraction_of_le h,?_⟩
  refine (withDensity_congr_ae ?_).trans
    (ν.withDensity_rnDeriv_eq μ (Measure.absolutelyContinuous_of_le h))
  filter_upwards [ν.rnDeriv_lt_top μ] with x hx using ENNReal.ofReal_toReal hx.ne

theorem capped_exists (ha : Fraction μ A) (h : ν ≤ partMeasure μ A)
    (hm : ν.real univ=b) : ∃ f, Capped μ A b f ∧ partMeasure μ f = ν := by
  obtain ⟨f,hf,he⟩ := part_exists (h.trans ha.part_le)
  refine ⟨f,⟨hf,part_le hf ha (he.le.trans h),?_⟩,he⟩
  rw [← part_mass hf,he,hm]

end Orchard

end Directions
