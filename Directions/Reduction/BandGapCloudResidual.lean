module

public import Directions.Reduction.BandGapCloudCenter

/-!
# Positive residual variance and orthogonality to the first coordinate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {S : Finset ℂ} {p q : ℂ} {c a b : ℝ}

/-- Zero residual variance for any regression line would put all points on one line. -/
theorem residual_mass (hg : General S) (hn : 2 < S.card) (c : ℝ) :
    0 < mass S (residual S c) := by
  refine sum_pos' (fun _ _ => sq_nonneg _) ?_
  by_contra! h
  have hz (x) (hx : x ∈ S) : vert S x = c * horiz S x :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h x hx) (sq_nonneg _)))
  obtain ⟨x,hx,y,hy,z,hz',hxy,hxz,hyz⟩ := two_lt_card.mp hn
  apply hg x hx y hy z hz' hxy hxz hyz
  rw [collinear_iff_turn hxy hxz, turn, det, sub_re, sub_im, sub_re, sub_im]
  have hdiff (q) (hq : q ∈ S) : q.im - x.im = c * (q.re - x.re) := by
    have hv := hz q hq
    have hw := hz x hx
    unfold vert horiz at hv hw
    linarith
  rw [hdiff y hy, hdiff z hz']
  ring

def regression (S : Finset ℂ) :=
  (∑ p ∈ S, horiz S p * vert S p) / mass S (horiz S)

theorem residual_orthogonal (hs : Regular S) (hn : 2 < S.card) :
    ∑ p ∈ S, horiz S p * residual S (regression S) p = 0 := by
  have he (p : ℂ) : horiz S p * residual S (regression S) p =
      horiz S p * vert S p - regression S * (horiz S p)^2 := by
    rw [residual]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum]
  change _ - regression S * mass S (horiz S) = 0
  rw [regression, div_mul_cancel₀ _ (horiz_mass hs hn).ne', sub_self]

end BandGap

end Directions
