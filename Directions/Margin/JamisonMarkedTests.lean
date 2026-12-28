module

public import Directions.Margin.Tint28Asymptotic

/-!
# Exact tests of the defect in a thinning procedure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Sift BandGap.Tint
open scoped Classical
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}
open MeasureTheory Filter
open scoped Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {Q : ℕ → Finset ℂ}
variable {R : ℕ → Finset ℂ} {e : ℕ → ℝ} {D : ℝ}


theorem jamison_marked_budget (h : Grouped P A δ) (hs : A ⊆ P)
    (hu : ∀ w, ‖Z w‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B)
    (ha : Approx Z B δ ε) (he : 0 ≤ ε) (hm : ((lines P).card:ℝ) ≤ c * P.card) :
    -(∑ e ∈ A ×ˢ A, corr Z e) ≤ (2*c-3+δ) * P.card * A.card +
      (ε/2 + 2*δ) * (P.card:ℝ)^2 :=
  Tint.budget h hs hu hb ha he hm

theorem jamison_marked_score {D : ℝ} (h : Grouped P A δ) (hs : A ⊆ P)
    (hn : A.Nonempty) (hD : (P.card:ℝ) ≤ D * A.card)
    (hd : 0 ≤ δ) (hc : 3/2 ≤ c)
    (hu : ∀ w, ‖Z w‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B)
    (ha : Approx Z B δ ε) (he : 0 ≤ ε) (hm : ((lines P).card:ℝ) ≤ c * P.card) :
    -score A Z ≤ (2*c-3+δ) * D + (ε/2 + 2*δ) * D^2 :=
  score_estimate h hs hn hD hd hc hu hb ha he hm

theorem jamison_marked_test (h : Admission R Q μ e B c D)
    (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    -total μ Z ≤ (2*c-3)*D :=
  marked_test h hu hz

end Directions
