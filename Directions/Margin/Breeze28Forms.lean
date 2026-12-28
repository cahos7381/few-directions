module

public import Directions.Margin.Breeze28Chief

/-!
# From a prescribed margin for the principal conic to the full classification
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

open RimSpectrum Wiring.Sectors Turn Turn.Petals Jet Corners

theorem of_principal {η : ℝ} (hη : 0 < η) (he' : η ≤ 1/10)
    {M : ℕ} (h : ∀ P : Finset ℂ, General P → M ≤ P.card →
      InBand η P.card (lines P).card → Chief P 2) :
    ∃ N : ℕ, Conclusions η N := by
  obtain ⟨K,hK⟩ := covers_first hη
  let N := max K M
  have chief {P : Finset ℂ} (hg : General P) (hn : N≤P.card)
      (hm : InBand η P.card (lines P).card) : Chief P 2 :=
    h P hg (max_le_iff.mp hn).2 hm
  have big {n : ℕ} (hn : N≤n) : 2000≤n ∧ InBand η n (3*firstOrder n) :=
    hK n (max_le_iff.mp hn).1
  refine ⟨N,?_,?_,?_,?_,?_⟩
  · intro P hg hn hm
    exact ViewPencils.chief_fits hg (big hn).1 hm (chief hg hn (covers_low hη (by omega)))
  · intro P hg hn hm
    have hc := chief hg hn (covers_low hη (by omega))
    constructor
    · exact equality_residue (big hn).1 hg hc hm
    rintro ⟨hr,hf⟩
    exact ((equality (big hn).1).mpr
      ⟨P.card/2,Nat.odd_iff.mpr (by omega),by omega,hf⟩).2.2.2
  · intro P hn m hm
    rw [←RimSpectrum.classification (big hn).1 (RimSpectrum.narrow he' hm)]
    constructor
    · rintro ⟨hg,rfl,hf⟩
      exact ⟨hg,chief hg hn hm,rfl,hf⟩
    rintro ⟨hg,-,hl,hf⟩
    exact ⟨hg,hl,hf⟩
  · intro n hn m hm
    rw [←RimSpectrum.spectrum (big hn).1 (RimSpectrum.narrow he' hm)]
    constructor
    · rintro ⟨P,rfl,hg,rfl,hf⟩
      exact ⟨P,rfl,hg,chief hg hn hm,rfl,hf⟩
    rintro ⟨P,hp,hg,-,hl,hf⟩
    exact ⟨P,hp,hg,hl,hf⟩
  intro n hn
  obtain ⟨ha,hb⟩ := big hn
  refine ⟨first_example ha,?_⟩
  rintro m ⟨P,rfl,hg,rfl,hf⟩
  by_contra! hx
  have hm : InBand η P.card (lines P).card := (Nat.cast_le.mpr hx.le).trans hb
  exact hx.not_ge ((first_minimum ha).2 ⟨P,rfl,hg,chief hg hn hm,rfl,hf⟩)

theorem forms (hb : Budget) : ∃ N : ℕ, Conclusions (1/500) N := by
  obtain ⟨M,h⟩ := principal hb
  refine of_principal (by norm_num) (by norm_num) (M := M) ?_
  intro P hg hn hm
  apply h P hg hn
  simpa only [InBand,show (3/2+1/500 : ℝ) = 1.502 by norm_num] using hm

end BandGap.Breeze

end Directions
