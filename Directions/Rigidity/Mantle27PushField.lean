module

public import Directions.Rigidity.Mantle27PushPair

/-!
# The exact external field after passing to a masked projection
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]

theorem field_background (hk : LogBound (ω+ν) L)
    (hv : Integrable (polyField R p) ν) (hu : Fraction ν u) :
    (∫ x, externalField R p (background ω ν) x * u x ∂ν) =
    (∫ x, polyField R p x * u x ∂ν) -
      ((∫ x, logPotential ν 1 x * u x ∂ν) + ∫ x, logPotential (ω+ν) 1 x * u x ∂ν) := by
  have h₁ : Integrable (logPotential ν 1) ν := hk.mask.integrable (fraction_one ν)
  have h₂ : Integrable (logPotential (ω+ν) 1) ν :=
    (hk.integrable (fraction_one _)).mono_measure (mask_sub _ _)
  rw [← integral_add (hu.box.integrable_prod h₁) (hu.box.integrable_prod h₂),
    ← integral_sub (hu.box.integrable_prod hv)
      ((hu.box.integrable_prod h₁).fun_add (hu.box.integrable_prod h₂))]
  apply integral_congr_ae
  filter_upwards [ae_mono (mask_sub ω ν) hk] with x hx
  obtain ⟨iω,iν⟩ := integrable_add_measure.mp hx.1
  unfold logPair at iω iν
  simp only [externalField,background,logPotential,Pi.one_apply,mul_one,
    integral_add_measure iω iν]
  ring

structure FieldFit (μ : Measure ℂ) (s : ℝ) (A : Set ℂ) (F : ℂ → ℂ)
    (R : ℝ) (p : Polynomial ℝ) : Prop where
  fit : ∀ᵐ x ∂μ.restrict A, externalAt F s x = polyField R p (realCoord s x)
  integrable : Integrable (polyField R p) (coordMask μ s A)

omit [IsFiniteMeasure μ] in
theorem Projects.push_field (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hA : MeasurableSet A) (hfa : f =ᵐ[μ] A.indicator f)
    (hF : FieldFit μ s A F R p) :
    (∫ x, externalAt F s x * f x ∂μ) = ∫ y, polyField R p y * u y ∂coordMask μ s A := by
  rw [integral_supported hfa hA]
  have he : externalAt F s =ᵐ[μ.restrict A] fun x => polyField R p (realCoord s x) := hF.fit
  exact (integral_congr_ae (he.mul (EventuallyEq.refl _ f))).trans
    (hf _ (polyField_measurable R p) hF.integrable)

theorem Projects.push_score (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (ha : A ⊆ D)
    (hcap : Capped μ (mark A) b f) (hu : Fraction (coordMask μ s A) u)
    (hi : Integrable (Function.uncurry (logDistance (project s))) (μ.prod μ))
    (hh : LogBound (coordMask μ s D) L) (hF : FieldFit μ s A F R p) :
    projectedScore μ (mark A) (mark D) F s f =
      objective (coordMask μ s A) logPair
        (externalField R p (background (coordMask μ s (D \ A)) (coordMask μ s A))) u := by
  have hh' : LogBound (coordMask μ s (D \ A) + coordMask μ s A) L := by
    rwa [coordMask_split hA ha]
  have hm := hh.mono (coordMask_mono ha)
  have heA := hf.push_pair (mark_projects μ hA s) hA hA (Subset.refl _) hcap.supported
    (mark_supported μ A) hcap.fraction (fraction_mark hA) (fraction_one _) hi hm
  have heD := hf.push_pair (mark_projects μ hD s) hA hD ha hcap.supported
    (mark_supported μ D) hcap.fraction (fraction_mark hD) (fraction_one _) hi hh
  rw [projectedScore,heightAt,objective,
    hf.push_energy hA hcap.supported hcap.fraction hu hi hm,heA,heD,
    hf.push_field hA hcap.supported hF,field_background hh' hF.integrable hu,
    coordMask_split hA ha]
  ring

end Directions.Mantle
