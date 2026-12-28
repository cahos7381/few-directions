module

public import Directions.Reduction.Trace27SharpBridge
public import Directions.Reduction.JamisonCubicCenter

/-!
# Three analytic inputs suffice for the sharp rigidity theorem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter BandGap Canopy Trace Trace.SampleScreen Trace.CutKernel
open scoped Classical Topology ENNReal

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem jamison_sharp_singularity (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : Clear μ)
    (ht : ∀ o ∈ live μ, Λ = ENNReal.ofReal (3/2) • visible μ o →
      MatrixMinimum (centered μ o) → CutInput (centered μ o) (chartLaw Λ) Set.univ (radius o)) :
    chartLaw Λ ⟂ₘ volume := by
  obtain ⟨⟨_,o,ho,he,_,hm⟩,_⟩ := jamison_sharp_active h hd hc
  exact sharp_singularity h hd.law o he.le hm (ht o ho he hm)

theorem jamison_sharp_bridge
    (hc : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ → Clear ν)
    (hn : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ → ¬ chartLaw Γ ⟂ₘ volume)
    (ht : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
      SharpCloud P ν D a → AngularControl P ν Γ →
        ∀ o ∈ live ν, Γ = ENNReal.ofReal (3/2) • visible ν o →
        MatrixMinimum (centered ν o) →
        CutInput (centered ν o) (chartLaw Γ) Set.univ (radius o)) :
    ∃ N, Jet.rigid_above N := by
  apply jamison_band_angular_reduction.mpr
  rintro ⟨P,ν,Γ,D,a,h,hd⟩
  exact hn h hd (jamison_sharp_singularity h hd (hc h hd) (ht h hd))

end Directions
