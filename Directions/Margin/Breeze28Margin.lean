module

public import Directions.Margin.JamisonMovingBudget
public import Directions.JamisonRotationBudget

/-!
# An explicit gain of 1/500 over three halves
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

open Wiring.Sectors RimSpectrum

theorem budget : Budget := by
  intro ρ hp Γ γ hΓ hγ R h
  exact jamison_rotation_impossible h

theorem chief :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ 1.502 * P.card → Chief P 2 :=
  principal budget

theorem classification : ∃ N : ℕ, Conclusions (1/500) N :=
  forms budget

theorem band {n m : ℕ} : InBand (1/500) n m ↔ 500*m ≤ 751*n := by
  have he : InBand (1/500) n m ↔ (500:ℝ)*m ≤ 751*n := by
    unfold InBand
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  norm_cast

theorem exceptional :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → ∀ m : ℕ, 500*m ≤ 751*P.card →
      ((General P ∧ (lines P).card = m ∧ ¬Jet.fits P) ↔
        ∃ h, m = 3*h ∧ (Circular P h ∨ Central P h)) := by
  obtain ⟨N,h⟩ := classification
  exact ⟨N,fun P hn m hm => h.forms P hn m (band.mpr hm)⟩

theorem counts :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 500*m ≤ 751*n →
      ((∃ P : Finset ℂ, P.card = n ∧ General P ∧ (lines P).card = m ∧ ¬Jet.fits P) ↔
        3 ∣ m ∧ 3*(2*(n/4)+min 1 (n%4)) ≤ m) := by
  obtain ⟨N,h⟩ := classification
  exact ⟨N,fun n hn m hm => h.counts n hn m (band.mpr hm)⟩

end BandGap.Breeze

end Directions
