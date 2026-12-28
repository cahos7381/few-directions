module

public import Directions.Classification.Escape28
public import Directions.JamisonExplicitMargin

/-!
# The full lossless classification window

The endpoint is the proved lower bound on continuous rotation costs.
The general-position hypotheses below impose no size or symmetry
condition on a convex subset. The size threshold may depend on c.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions

open BandGap Wiring.Sectors RimSpectrum Chord Chord.Four
variable {c : ℝ}

/-- All five clauses, including the exact equality classification and the
least failure count, throughout any fixed interval below the rotation bound. -/
theorem jamison_lossless_classification (hc : 3/2 < c) (ht : c < 69880/45961) :
    ∃ N : ℕ, Conclusions (c-3/2) N := by
  obtain ⟨M,h⟩ := jamison_escape_chief ht
  apply Breeze.of_principal (M:=M) (by linarith) (by linarith)
  intro P hg hn hm
  exact h P hg hn (by simpa only [InBand,add_sub_cancel] using hm)

theorem jamison_lossless_forms (hc : 3/2 < c) (ht : c < 69880/45961) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N≤P.card → ∀ m : ℕ, (m:ℝ)≤c*P.card →
      ((General P ∧ (lines P).card=m ∧ ¬Jet.fits P) ↔
        ∃ h, m=3*h ∧ (Circular P h ∨ Central P h)) := by
  obtain ⟨N,h⟩ := jamison_lossless_classification hc ht
  exact ⟨N,fun P hn m hm => h.forms P hn m (by simpa only [InBand,add_sub_cancel] using hm)⟩

theorem jamison_lossless_counts (hc : 3/2 < c) (ht : c < 69880/45961) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ m : ℕ, (m:ℝ)≤c*n →
      ((∃ P : Finset ℂ, P.card=n ∧ General P ∧ (lines P).card=m ∧ ¬Jet.fits P) ↔
        3∣m ∧ 3*(2*(n/4)+min 1 (n%4))≤m) := by
  obtain ⟨N,h⟩ := jamison_lossless_classification hc ht
  exact ⟨N,fun n hn m hm => h.counts n hn m (by simpa only [InBand,add_sub_cancel] using hm)⟩

theorem jamison_lossless_distances (ht : c < 69880/45961) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card → CappedLaw P := by
  obtain ⟨N,h⟩ := jamison_escape_chief ht
  refine ⟨max N 2000,?_⟩
  intro P hg hn hm
  have hw : InBand (1/10) P.card (lines P).card :=
    hm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact chief_law hg (h P hg (by omega) hm) (by omega) (RimSpectrum.narrow le_rfl hw)

end Directions

