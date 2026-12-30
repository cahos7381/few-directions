module

public import Addenda.Limits.BandGapUniformPowers

/-!
# Short rotations separate every pair in a cluster of prescribed diameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

variable {x y a b w z : ℂ} {k h : ℕ}

def turns (w : ℂ) := ⌊1/(8*‖w-1‖)⌋₊ + 1

theorem short_gap {i j : ℕ} (hpos : 0 < ‖w-1‖) (hj : j < turns w) :
    ((2*(j-i):ℕ):ℝ) * ‖w-1‖ ≤ 1/4 := by
  have hn : j ≤ ⌊1/(8*‖w-1‖)⌋₊ := Nat.le_of_lt_succ hj
  have hle : ((j-i:ℕ):ℝ) ≤ (⌊1/(8*‖w-1‖)⌋₊:ℝ) := by
    exact_mod_cast (Nat.sub_le _ _).trans hn
  have he := (le_div_iff₀ (by positivity : 0 < 8*‖w-1‖)).mp
    (hle.trans (Nat.floor_le (by positivity)))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem separated_turns {i j : ℕ} (hw : ‖w‖ = 1) (hpos : 0 < ‖w-1‖)
    (hij : i < j) (hj : j < turns w)
    (hy : ‖y‖ = 1) (hd : ‖x-y‖ ≤ ‖w-1‖) :
    w^(2*i)*x ≠ w^(2*j)*y := by
  intro he
  have hw' : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have ha : 2*j = 2*i + 2*(j-i) := by omega
  rw [ha, pow_add, mul_assoc] at he
  have hx := mul_left_cancel₀ (pow_ne_zero _ hw') he
  rw [hx, ← sub_one_mul, norm_mul, hy, mul_one] at hd
  exact (step_lower hw hpos (show 2 ≤ 2*(j-i) by omega)
    (short_gap hpos hj)).not_ge hd

end BandGap

end Directions
