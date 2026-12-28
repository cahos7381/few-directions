module

public import Directions.Rigidity.BandGapSightBand

/-!
# A diffuse intermediate conditional mass provides uncountably many scales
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


def XDiffuse (ρ : Measure ℂ) := ∀ x : ℝ, ρ {z | z.re = x} = 0

def intermediate (p q : ℂ) := {z : ℂ | 0 < sightFactor p q z.re}

theorem factor_null (hne : p.re ≠ q.re) (hd : XDiffuse ρ) (hs : 0 < s) :
    ρ ((fun z : ℂ => sightFactor p q z.re) ⁻¹' {s}) = 0 := by
  by_cases h : ∃ x, sightFactor p q x = s
  · obtain ⟨x,hx⟩ := h
    refine measure_mono_null ?_ (hd x)
    intro z hz
    change sightFactor p q z.re = s at hz
    exact sight_factor_injective hne (hz.symm ▸ hs) (hx.symm ▸ hs) (hz.trans hx.symm)
  refine measure_mono_null ?_ (measure_empty (μ:=ρ))
  intro z hz
  exact (h ⟨z.re,hz⟩).elim

theorem sight_between [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hne : p.re ≠ q.re) (hv : slope p q = v) (hd : XDiffuse ρ)
    (hm : 0 < ρ (intermediate p q))
    (hp : ObserverNormal μ γ v p ρ) (hq : ObserverNormal μ γ v q σ) :
    ¬ (BetweenScales γ v).Countable := by
  intro hc
  have hz : ρ ((fun z : ℂ => sightFactor p q z.re) ⁻¹' BetweenScales γ v) = 0 := by
    rw [← Set.biUnion_preimage_singleton,measure_biUnion_null_iff hc]
    exact fun _ hs => factor_null hne hd hs.1
  have ha := ae_iff.mp (factor_between_ae hne hv hp hq)
  apply hm.ne'
  refine measure_mono_null ?_ (measure_union_null hz ha)
  intro z h
  exact or_iff_not_imp_left.mpr fun hn hb => hn (hb h)

end BandGap

end Directions
