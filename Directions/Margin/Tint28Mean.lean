module

public import Directions.Margin.Tint28Group

/-!
# A finite mean-correlation bound with no fitted direction distribution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}


def score (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) :=
  (∑ e ∈ A ×ˢ A, corr Z e) / (A.card:ℝ)^2

theorem score_estimate {D : ℝ} (h : Grouped P A δ) (hs : A ⊆ P)
    (hn : A.Nonempty) (hD : (P.card:ℝ) ≤ D * A.card)
    (hd : 0 ≤ δ) (hc : 3/2 ≤ c)
    (hu : ∀ w, ‖Z w‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B)
    (ha : Approx Z B δ ε) (he : 0 ≤ ε) (hm : ((lines P).card:ℝ) ≤ c * P.card) :
    -score A Z ≤ (2*c-3+δ) * D + (ε/2 + 2*δ) * D^2 := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hn
  rw [score,←neg_div,div_le_iff₀ (by positivity)]
  refine (budget h hs hu hb ha he hm).trans ?_
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*c-3+δ by linarith)) hp.le
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2)
    (show 0 ≤ ε/2+2*δ by linarith)
  linarith

end BandGap.Tint

end Directions
