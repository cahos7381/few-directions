module

public import Directions.Rigidity.Mantle27Coordinate

/-!
# Bilinear projection of the covered logarithmic kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}

theorem LogBound.mono {ν ω : Measure ℝ} (h : LogBound ν L) (he : ω ≤ ν) : LogBound ω L := by
  filter_upwards [ae_mono he h] with x hx
  exact ⟨hx.1.mono_measure he,
    (integral_mono_measure he (ae_of_all _ fun _ => norm_nonneg _) hx.1.norm).trans hx.2⟩

theorem LogBound.integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : LogBound ν L) (hv : Fraction ν v) : Integrable (logPotential ν v) ν :=
  integrable_potential h.joint hv.box

omit [IsFiniteMeasure μ] in
theorem Projects.log_control (hg : Projects (μ.restrict D) (realCoord s) g v)
    (hD : MeasurableSet D) (hgd : g =ᵐ[μ] D.indicator g)
    (hh : LogBound (coordMask μ s D) L) (ha : A ⊆ D) :
    ∀ᵐ x ∂μ.restrict A, potential μ (logDistance (project s)) g x =
      logPotential (coordMask μ s D) v (realCoord s x) := by
  have h := ae_mono (coordMask_mono ha) hh
  filter_upwards [((realCoord_continuous s).measurable.quasiMeasurePreserving
    (μ.restrict A)).ae h] with x hx
  simp only [potential,realCoord_log]
  exact hg.support_integral hgd hD (Real.measurable_log.comp
    (measurable_const.sub measurable_id)) hx.1

theorem Projects.push_pair (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hg : Projects (μ.restrict D) (realCoord s) g v)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (ha : A ⊆ D)
    (hfa : f =ᵐ[μ] A.indicator f) (hgd : g =ᵐ[μ] D.indicator g)
    (hf₀ : Fraction μ f) (hg₀ : Fraction μ g) (hv : Fraction (coordMask μ s D) v)
    (hi : Integrable (Function.uncurry (logDistance (project s))) (μ.prod μ))
    (hh : LogBound (coordMask μ s D) L) :
    interact μ (logDistance (project s)) f g =
      ∫ y, logPotential (coordMask μ s D) v y * u y ∂coordMask μ s A := by
  rw [interact_eq_potential hi hf₀.box hg₀.box,integral_supported hfa hA]
  have ht : potential μ (logDistance (project s)) g =ᵐ[μ.restrict A]
      (fun x => logPotential (coordMask μ s D) v (realCoord s x)) := hg.log_control hD hgd hh ha
  exact (integral_congr_ae (ht.mul (EventuallyEq.refl _ f))).trans
    (hf _ (logPotential_measurable _ hv.measurable)
      ((hh.integrable hv).mono_measure (coordMask_mono ha)))

theorem Projects.push_energy (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hA : MeasurableSet A) (hfa : f =ᵐ[μ] A.indicator f) (hf₀ : Fraction μ f)
    (hu : Fraction (coordMask μ s A) u)
    (hi : Integrable (Function.uncurry (logDistance (project s))) (μ.prod μ))
    (hh : LogBound (coordMask μ s A) L) :
    interact μ (logDistance (project s)) f f = interact (coordMask μ s A) logPair u u := by
  rw [interact_eq_potential hh.joint hu.box hu.box]
  exact hf.push_pair hf hA hA (Subset.refl _) hfa hfa hf₀ hf₀ hu hi hh

end Directions.Mantle
