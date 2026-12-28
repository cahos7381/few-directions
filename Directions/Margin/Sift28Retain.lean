module

public import Directions.Margin.Sift28Scale

/-!
# Changing the denominator and retaining the conic obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {P A Q : Finset ℂ} {C α : ℝ}

theorem retain_count (hs : A ⊆ P) (ha : ((A.card : ℝ)) ≤ 0.01205 * P.card) :
    0.98795 * (P.card : ℝ) ≤ (P \ A).card := by
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  linarith

theorem retain_half (hc : 0.98795 * (P.card : ℝ) ≤ Q.card) :
    P.card ≤ 2 * Q.card := by
  have hh : (P.card : ℝ) ≤ 2 * Q.card := by
    linarith [Nat.cast_nonneg (α := ℝ) P.card]
  exact_mod_cast hh

theorem retain_ratio (hm : ((lines P).card : ℝ) ≤ 1.502 * P.card) (hs : Q ⊆ P)
    (hc : 0.98795 * (P.card : ℝ) ≤ Q.card) :
    ((lines Q).card : ℝ) ≤ 1.5204 * Q.card := by
  have hle : ((lines Q).card : ℝ) ≤ (lines P).card := by
    rw [card_lines, card_lines]
    exact Nat.cast_le.mpr (card_le_card (codes_mono hs))
  linarith [Nat.cast_nonneg (α := ℝ) P.card]

theorem retain_regular (hg : Regular P) (hs : Q ⊆ P) : Regular Q :=
  ⟨hg.gen.mono hs, hg.sep.mono (coe_subset.mpr hs)⟩

theorem retain_nochief (hg : General P) (hm : ((lines P).card : ℝ) ≤ 1.502 * P.card)
    (hc : ¬ Chief P 2) (hn : max 8 (curveLimit 4) ≤ P.card)
    (hs : Q ⊆ P) (hd : P.card ≤ 2 * Q.card) : ¬ Chief Q 2 := by
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  rintro ⟨X,hx,ho,hh,-⟩
  exact exclude_conic hg (by omega) (directions_two (ratio_eight_fifths hm)) hc hn₂
    (hx.trans hs) (by omega) ho

theorem retain_power (hC : 0 < C) (hp : Power P A C α) (hd : P.card ≤ 2 * (P \ A).card) :
    Frost.DiskCount (P \ A) (2*C) α := by
  intro z r hr
  have he : (P.card : ℝ) ≤ 2 * (P \ A).card := by exact_mod_cast hd
  refine (hp z r hr).trans (max_le_max le_rfl ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr α)
  linarith [mul_le_mul_of_nonneg_left he hC.le]

end Directions.BandGap.Sift
