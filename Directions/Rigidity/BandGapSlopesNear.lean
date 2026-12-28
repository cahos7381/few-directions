module

public import Directions.Rigidity.BandGapSlopesNormal

/-!
# Negligible near targets and zero linear density under angle absolute continuity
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

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem slope_near_product [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ u ∂μ.prod γ, κ u ≠ 0 → NearNegligible μ γ u.2 u.1 := by
  have hf := Measure.quasiMeasurePreserving_snd (μ:=μ) |>.ae (slope_flat hd hn h ha)
  have ht := slope_exchange h (slope_target_diffuse hd hn h)
  filter_upwards [hf,slope_on_line hd h,slope_ready_target h,ht]
    with u hv hl hq hu hne
  refine near_of_normal_targets hv hne ?_
  filter_upwards [hl,hq,hu] with q h₁ h₂ h₃
  exact ⟨h₁,κ (q,u.2),h.finite _,h₃,observer_normal_of_ready (u:=(q,u.2)) h₂⟩

theorem slope_near_ae [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ p ∂μ, ∀ᵐ v ∂μ.map (slope p), NearNegligible μ γ v p := by
  have hs := Measure.ae_ae_of_ae_prod (slope_near_product hd hn h ha)
  filter_upwards [hs,slope_target_ae h MeasurableSet.univ] with p hp he
  rw [targetSlopes,Measure.restrict_univ] at he
  have hm : Measurable (fun v => κ (p,v) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      ((slope_law_measurable h).comp (measurable_const.prodMk measurable_id))
  rw [he,ae_withDensity_iff hm]
  filter_upwards [hp] with v hv hne
  exact hv (Measure.measure_univ_ne_zero.mp hne)

theorem slope_zero_line [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ)
    (hac : γ ≪ volume) : ∀ᵐ p ∂μ, ZeroLineDensity μ p := by
  filter_upwards [slope_near_ae hd hn h ha,slope_target_ae h MeasurableSet.univ]
    with p hp he
  rw [targetSlopes,Measure.restrict_univ] at he
  have hw : μ.map (slope p) ≪ γ := he ▸ withDensity_absolutelyContinuous _ _
  exact zero_line_of_angles hac hw hp
    ((Measure.map_ne_zero_iff (slope_measurable p).aemeasurable).mpr (by exact NeZero.ne μ))

end BandGap

end Directions
