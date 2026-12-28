module

public import Directions.Rigidity.BandGapSightWindow

/-!
# Almost every intermediate target yields a comparison scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


theorem x_interval_inside {S : Set ℝ} (h : S ∈ 𝓝 x) :
    ∃ I : XInterval, x ∈ xInterval I ∧ xInterval I ⊆ S := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show x < x+δ by linarith)
  refine ⟨(a,b),⟨ha',hb⟩,?_⟩
  intro y hy
  change (a:ℝ) < y ∧ y < (b:ℝ) at hy
  apply he
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem x_interval_factor (hp : 0 < sightFactor p q x)
    (h₁ : l < sightFactor p q x) (h₂ : sightFactor p q x < h) :
    ∃ I : XInterval, x ∈ xInterval I ∧ FactorBand p q I l h := by
  obtain ⟨I,hi,he⟩ := x_interval_inside ((sight_factor_continuous hp).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show sightFactor p q x ∈ Set.Ioo l h from ⟨h₁,h₂⟩)))
  exact ⟨I,hi,fun _ hx => he hx⟩

theorem positive_tubes (ρ : Measure ℂ) :
    ∀ᵐ z ∂ρ, ∀ I : XInterval, z.re ∈ xInterval I → 0 < ρ (xTube I) := by
  refine ae_all_iff.mpr fun I => ?_
  by_cases h : 0 < ρ (xTube I)
  · exact Eventually.of_forall fun _ _ => h
  rw [ae_iff]
  apply measure_mono_null _ (nonpos_iff_eq_zero.mp (le_of_not_gt h))
  intro z hz
  exact not_imp.mp hz |>.1

theorem factor_between_ae [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hne : p.re ≠ q.re) (hv : slope p q = v)
    (hp : ObserverNormal μ γ v p ρ) (hq : ObserverNormal μ γ v q σ) :
    ∀ᵐ z ∂ρ, 0 < sightFactor p q z.re → sightFactor p q z.re ∈ BetweenScales γ v := by
  filter_upwards [positive_tubes ρ] with z hz hx
  refine ⟨hx,fun l h hl hl' hh => ?_⟩
  obtain ⟨I,hi,he⟩ := x_interval_factor hx hl' hh
  exact witness_of_tube hne hv hl he (hz I hi) hp hq

end BandGap

end Directions
