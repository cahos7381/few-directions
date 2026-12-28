module

public import Directions.Rigidity.Trace27OrdinaryInput
public import Directions.Rigidity.Mantle27Universal
public import Directions.Rigidity.BandGapAbsoluteReduction
public import Directions.JamisonSharpBridge

/-!
# The limiting counterexample is impossible given the potential and ordinary-cut statements
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open BandGap CutKernel SampleScreen Mantle
open scoped Classical Topology

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem active_not_singular (hd : AngularControl Q μ Λ)
    (ha : activeSlopes μ Λ ≪ volume) : ¬ chartLaw Λ ⟂ₘ volume := by
  intro hs
  have hsub : activeSlopes μ Λ ≤ chartLaw Λ := Measure.map_mono hd.sub chart_measurable
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ha (hs.mono hsub le_rfl)
  have hu : 1 ≤ (activeSlopes μ Λ).real univ := by
    rw [activeSlopes,Measure.real,Measure.map_apply chart_measurable MeasurableSet.univ,preimage_univ]
    exact hd.mass.1
  norm_num [hz] at hu

theorem sharp_input (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (ht : OrdinaryCuts μ (chartLaw Λ) univ) (o : ℂ) :
    CutInput (centered μ o) (chartLaw Λ) univ (SampleScreen.radius o) := by
  have := h.probability
  have := hd.law.finite
  exact ordinary_input (SampleScreen.radius_nonneg o) (sharp_bound h o) (sharp_screen h hd.law o)
    (sharp_observation h hd.law o) MeasurableSet.univ ht

theorem ordinary_impossible (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : Canopy.Clear μ) (ht : OrdinaryCuts μ (chartLaw Λ) univ) : False :=
  active_not_singular hd (sharp_absolute h hd).slope
    (jamison_sharp_singularity h hd hc (fun o _ _ _ => sharp_input h hd ht o))

theorem ordinary_bridge
    (hc : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ → Canopy.Clear ν)
    (ht : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ → OrdinaryCuts ν (chartLaw Γ) univ) :
    ∃ N, Jet.rigid_above N := by
  apply jamison_band_angular_reduction.mpr
  rintro ⟨P,ν,Γ,D,a,h,hd⟩
  exact ordinary_impossible h hd (hc h hd) (ht h hd)

def PencilsAtAllScales (μ Λ : Measure ℂ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ H R : ℝ, 512*K+512 < H ∧ H < R ∧
    ContinuousPencils μ (chartLaw Λ) H R (Ioo (-(K-1)) (K-1)) 1

theorem pencils_ordinary (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (ht : PencilsAtAllScales μ Λ) : OrdinaryCuts μ (chartLaw Λ) univ := by
  have := h.probability
  have := hd.law.finite
  exact cloud_ordinary_global h.cloud (by norm_num)
    (seen_bound (sharp_observation h hd.law 0)) ht

theorem pencils_impossible (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : Canopy.Clear μ) (ht : PencilsAtAllScales μ Λ) : False :=
  ordinary_impossible h hd hc (pencils_ordinary h hd ht)

theorem pencils_bridge
    (hc : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ →
        Canopy.Clear ν ∧ PencilsAtAllScales ν Γ) :
    ∃ N, Jet.rigid_above N := by
  apply jamison_band_angular_reduction.mpr
  rintro ⟨P,ν,Γ,D,a,h,hd⟩
  exact pencils_impossible h hd (hc h hd).1 (hc h hd).2

end LayerBridge

end Trace
end Directions
