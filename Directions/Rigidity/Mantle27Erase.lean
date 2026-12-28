module

public import Directions.Rigidity.Mantle27RestoreCost

/-!
# Deleting an approximation to the singular intercepts
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {C : Set ℂ} {r : ℝ}
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ} {ε : ℝ}

open scoped symmDiff

def IgnoresNull (s : ℝ) (P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ) : Prop :=
  ∀ N : Set ℝ, MeasurableSet N → volume N = 0 →
    P (mark (realCoord s ⁻¹' N)) (fun _ => 1) = 0

theorem nullWitness_covers (ν : Measure ℝ) [IsFiniteMeasure ν] {N : Set ℝ}
    (hn : volume N = 0) : N ≤ᵐ[ν] nullWitness ν volume := by
  let E := N \ nullWitness ν volume
  have h₁ : (volume.withDensity (ν.rnDeriv volume)) E = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_mono_null sdiff_subset hn)
  have h₂ : ν.singularPart volume E = 0 := by
    apply ae_subset.mp
    exact (nullWitness_full ν volume).mono fun _ h _ => h
  rw [ae_subset]
  change ν E = 0
  calc
    _ = (volume.withDensity (ν.rnDeriv volume) + ν.singularPart volume) E :=
      congrArg (fun m : Measure ℝ => m E) (ν.rnDeriv_add_singularPart volume).symm
    _ = _ := by rw [add_apply,h₁,h₂,zero_add]

def singularFibres (μ : Measure ℂ) (s : ℝ) :=
  realCoord s ⁻¹' nullWitness (μ.map (realCoord s)) volume

theorem measurable_singularFibres (μ : Measure ℂ) (s : ℝ) :
    MeasurableSet (singularFibres μ s) :=
  (realCoord_continuous s).measurable (nullWitness_measurable _ _)

theorem erased_nullBound (he : μ.real (singularFibres μ s ∆ C) ≤ ε) :
    NullBound (coordMask μ s Cᶜ) ε := by
  intro N hm hn
  have hπ := (realCoord_continuous s).measurable
  have hh := (hπ.quasiMeasurePreserving μ).ae (nullWitness_covers (μ.map (realCoord s)) hn)
  have hs : realCoord s ⁻¹' N ∩ Cᶜ ≤ᵐ[μ] singularFibres μ s ∆ C := by
    filter_upwards [hh] with x hx
    intro h
    exact Or.inl ⟨hx h.1,h.2⟩
  rw [coordMask,measureReal_def,Measure.map_apply hπ hm,Measure.restrict_apply (hπ hm)]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans he

theorem erased_cost (h : AngularForm μ P L) (hz : IgnoresNull s P)
    (hC : MeasurableSet C) (he : μ.real (singularFibres μ s ∆ C) ≤ ε) :
    P (mark C) (fun _ => 1) ≤ L*ε := by
  have hE := measurable_singularFibres μ s
  have h₀ : P (mark (singularFibres μ s)) (fun _ => 1) = 0 :=
    hz _ (nullWitness_measurable _ _) (nullWitness_null _ _)
  have hh := (h.gapLeft (fraction_mark hE) (fraction_mark hC) (fraction_one _)).trans
    ((h.bound _ _ ((fraction_mark hE).absDiff (fraction_mark hC)) (fraction_one _)).trans
      (mul_le_mul_of_nonneg_left ((mark_gap hE hC).trans he) h.nonneg))
  rw [h₀,zero_sub,abs_neg] at hh
  exact (le_abs_self _).trans hh

end Directions.Mantle
