module

public import Directions.Margin.Breeze28Setting

/-!
# A bound on the mass of moving cuts suffices at 751/500
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Breeze

open Filter MeasureTheory Set Mantle Plex Frost Orchard Mast
open Sail Trace Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
open scoped Classical Topology
variable {μ Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {C α : ℝ}

open Kinetic Wiring.Sectors

def Budget : Prop :=
  ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (Λ γ : Measure ℝ)
    [IsFiniteMeasure Λ] [IsFiniteMeasure γ] (R : ℝ),
    Setting ρ Λ γ R → Slab.mass Λ ≤ 3801 / 2500 → False

theorem excluded (hb : Budget) (h : Sift.Retained Q μ C α) : False := by
  obtain ⟨Q',μ',Λ',h',hfin,hu,hm,hw,hn⟩ := Turn28.extract h
  have := h'.probability
  have hl : ArcLimit Q' Λ' := ⟨hfin,hu,hm.trans_lt (by norm_num),hw⟩
  obtain ⟨γ,hγ,hs⟩ := setting h' hl hn
  apply hb _ _ _ _ hs
  rw [chart_mass]
  exact hm.trans (by norm_num)

theorem principal (hb : Budget) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ 1.502 * P.card → Chief P 2 := by
  by_contra! he
  obtain ⟨Q,μ,C,α,h⟩ := jamison_retained_reduction (fun N => by
    obtain ⟨P,hg,hn,hm,hc⟩ := he N
    exact ⟨P,hn,hg,hm,hc⟩)
  exact excluded hb h

end BandGap.Breeze

end Directions
