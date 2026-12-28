module

public import Directions.Margin.Breeze28Margin
public import Directions.Margin.JamisonFourFrequency

/-!
# The distance gap and quadratic count throughout the explicit interval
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

open RimSpectrum Chord Chord.Four

theorem capped :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → CappedLaw P := by
  obtain ⟨N,h⟩ := chief
  refine ⟨max N 2000,?_⟩
  intro P hg hn hm
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hb := band.mpr hm
  have hq : ((lines P).card:ℝ) ≤ 1.502 * P.card := by
    simpa only [InBand,show (3/2+1/500 : ℝ) = 1.502 by norm_num] using hb
  exact chief_law hg (h P hg hn hq) hn' (RimSpectrum.narrow (by norm_num) hb)

theorem distances :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 132) ∧
      P.card * (P.card-1) ≤ 264 * (lengths P).card := by
  obtain ⟨N,h⟩ := capped
  refine ⟨N,?_⟩
  intro P hg hn hm ho hw
  have hu := ((h P hg hn hm).2.2.2.1 ho hw).2.1
  have hc := hu.increase (quota_bounds ..).2
  refine ⟨?_,quadratic_count hc⟩
  intro r hr
  have hb := hc r hr
  rw [count_twice] at hb
  omega

end BandGap.Breeze

end Directions
