module

public import Directions.Reduction.BandGapCloudLimit
public import Directions.Conic.PencilAll

/-!
# Centering and positive horizontal variance after separating real parts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {S : Finset ℂ} {p q : ℂ} {c a b : ℝ}

def averageAt (S : Finset ℂ) (f : ℂ → ℝ) := (∑ p ∈ S, f p) / S.card

def horiz (S : Finset ℂ) (p : ℂ) := p.re - averageAt S Complex.re

def vert (S : Finset ℂ) (p : ℂ) := p.im - averageAt S Complex.im

def residual (S : Finset ℂ) (c : ℝ) (p : ℂ) := vert S p - c * horiz S p

theorem centered_sum (hs : S.Nonempty) (f : ℂ → ℝ) :
    ∑ p ∈ S, (f p - averageAt S f) = 0 := by
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, averageAt, mul_div_cancel₀ _ hn, sub_self]

theorem horiz_sum (hs : S.Nonempty) : ∑ p ∈ S, horiz S p = 0 :=
  centered_sum hs Complex.re

theorem vert_sum (hs : S.Nonempty) : ∑ p ∈ S, vert S p = 0 :=
  centered_sum hs Complex.im

theorem residual_sum (hs : S.Nonempty) (c : ℝ) : ∑ p ∈ S, residual S c p = 0 := by
  unfold residual
  rw [sum_sub_distrib, ← mul_sum, horiz_sum hs, vert_sum hs, mul_zero, sub_self]

theorem horiz_mass (hs : Regular S) (hn : 2 < S.card) :
    0 < mass S (horiz S) := by
  refine sum_pos' (fun _ _ => sq_nonneg _) ?_
  by_contra! h
  have hz (x) (hx : x ∈ S) : x.re = averageAt S Complex.re :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h x hx) (sq_nonneg _)))
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < S.card by omega)
  exact hxy (hs.sep hx hy ((hz x hx).trans (hz y hy).symm))

end BandGap

end Directions
