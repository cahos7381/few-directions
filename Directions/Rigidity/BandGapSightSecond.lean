module

public import Directions.Rigidity.BandGapSightPick

/-!
# Choosing a second normal observer from the conditional law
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


/-- Choose the more distant of two distinct horizontal coordinates on the same
side of the original observer. -/
theorem second_observer {P : ℂ → Prop} (p : ℂ) (hd : XDiffuse ρ) (hn : ρ ≠ 0)
    (hp : ∀ᵐ z ∂ρ, P z) :
    ∃ q, P q ∧ p.re ≠ q.re ∧ 0 < ρ (intermediate p q) := by
  have hg := hp.and (live_ae ρ)
  obtain ⟨q,_,⟨hq,hql⟩,hne⟩ := pick_of_ae
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hn)) (hg.and (x_ne_ae hd p.re))
  rcases hne.lt_or_gt with hl|hr
  · have h₁ : 0 < ρ {z | z.re < p.re} :=
      live_nhds hql (continuous_re.continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (show q.re ∈ Set.Iio p.re from hl)))
    obtain ⟨z,hz,⟨hz',hzl⟩,hzq⟩ := pick_of_ae h₁ (hg.and (x_ne_ae hd q.re))
    change z.re < p.re at hz
    rcases hzq.lt_or_gt with h|h
    · exact ⟨z,hz',hz.ne',intermediate_right hql hl h⟩
    exact ⟨q,hq,hl.ne',intermediate_right hzl hz h⟩
  have h₁ : 0 < ρ {z | p.re < z.re} :=
    live_nhds hql (continuous_re.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show q.re ∈ Set.Ioi p.re from hr)))
  obtain ⟨z,hz,⟨hz',hzl⟩,hzq⟩ := pick_of_ae h₁ (hg.and (x_ne_ae hd q.re))
  change p.re < z.re at hz
  rcases hzq.lt_or_gt with h|h
  · exact ⟨q,hq,hr.ne,intermediate_left hzl hz h⟩
  exact ⟨z,hz',hz.ne,intermediate_left hql hr h⟩

theorem sight_between_ae [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hn : ρ ≠ 0) (hd : XDiffuse ρ) (hp : ObserverNormal μ γ v p ρ)
    (hq : ∀ᵐ q ∂ρ, slope p q = v ∧ ∃ σ, ObserverNormal μ γ v q σ) :
    ¬ (BetweenScales γ v).Countable := by
  obtain ⟨q,⟨hv,σ,hs⟩,hne,hm⟩ := second_observer p hd hn hq
  exact sight_between hne hv hd hm hp hs

end BandGap

end Directions
