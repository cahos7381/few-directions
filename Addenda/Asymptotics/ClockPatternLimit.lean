/-
Few Directions Project. Apache-2.0.
-/
module

public import Addenda.Asymptotics.ClockPattern
public import Lift30.Background.Rigidity.Escape28LanternEscape

/-!
# Three-particle clock patterns have zero density

The constants may be chosen after observing the row, and may depend
on the truncation. This uses the original finite read-back criterion.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.ClockPattern

def rowPairs (P : Finset ℂ) (a b : ℝ) : Finset (ℂ × ℂ) :=
  (P ×ˢ P).filter fun q => ∃ z ∈ P, ∃ t : ℝ,
    meets t q.1 q.2 ∧ meets (t+a) q.1 z ∧ meets (t+b) q.2 z

theorem rowPairs_bound (P : Finset ℂ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (rowPairs P a b).card^2 ≤ P.card * Dilations.additive P :=
  clock_pairs ha hb (filter_subset ..) (fun _ h => (mem_filter.mp h).2)

theorem rowPairs_small {P : Finset ℂ} {q : ℕ}
    (he : q^2 * Dilations.additive P < P.card^3) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q * (rowPairs P a b).card < P.card^2 := by
  have hp : 0 < P.card := Nat.pos_of_ne_zero (fun h => by simp [h] at he)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (rowPairs_bound P ha hb)).trans_lt (by
    rw [mul_left_comm,show (P.card^2)^2 = P.card*P.card^3 by ring]
    exact Nat.mul_lt_mul_of_pos_left he hp)

end Directions.ClockPattern

namespace Directions.BandGap.Escape28.Shift

open ClockPattern

variable {F : ℕ → Finset ℂ} {m : ℤ → ℕ} {B A : ℕ}

theorem Samples.no_pattern (h : Samples F m B A) (q : ℕ) :
    ∀ᶠ T in atTop, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
      q * (rowPairs (F T) a b).card < (F T).card^2 := by
  filter_upwards [h.energy (q^2)] with T he a b ha hb
  exact rowPairs_small he ha hb

theorem Samples.no_pattern_list (h : Samples F m B A) (q K : ℕ) :
    ∀ᶠ T in atTop, ∀ W : Finset (ℝ × ℝ), W.card ≤ K →
      (∀ w ∈ W, w.1 ≠ 0 ∧ w.2 ≠ 0) →
      q * (W.biUnion fun w => rowPairs (F T) w.1 w.2).card < (F T).card^2 := by
  filter_upwards [h.no_pattern (q*(K+1)),h.energy 1] with T hon he W hw hn
  have hp : 0 < (F T).card := Nat.pos_of_ne_zero (fun h => by simp [h] at he)
  have hb := Nat.mul_le_mul_left (q*(K+1)) (card_biUnion_le
    (s:=W) (t:=fun w => rowPairs (F T) w.1 w.2))
  rw [mul_sum] at hb
  have ht : q*(K+1)*(W.biUnion fun w => rowPairs (F T) w.1 w.2).card ≤
      W.card*(F T).card^2 := by
    apply hb.trans
    exact sum_le_card_nsmul _ _ _ (fun w hx => (hon _ _ (hn _ hx).1 (hn _ hx).2).le)
  rw [mul_comm q, mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_left (ht.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by omega : W.card < K+1) (pow_pos hp 2)))

end Directions.BandGap.Escape28.Shift
