module

public import Directions.Reduction.JamisonExchangeLimit

/-!
# Exponential costs for a prescribed number of altered columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}


variable {D E : ℝ} {r k : ℕ}

theorem scale_room (hn : 2≤n) (hd : 1≤D) :
    room D n ≤ Real.exp ((n:ℝ)*(4+6*D)) := by
  have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
  have hd' := zero_le_one.trans hd
  have hb : (n:ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp n]
  have ht : D ≤ Real.exp D := by linarith only [Real.add_one_le_exp D]
  calc
    _ = 2 * ((n:ℝ)^3) * (D^n)^6 := by unfold room;ring
    _ ≤ Real.exp n * (Real.exp n)^3 * ((Real.exp D)^n)^6 := by
      gcongr
      exact hn'.trans hb
    _ = _ := by
      simp only [←Real.exp_natCast_mul,←Real.exp_add]
      push_cast
      ring_nf

theorem room_ge (hn : 2≤n) (hd : 1≤D) :
    1 ≤ (n:ℝ) * ((n * (D^n)^3)^2) := by
  have hp : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (one_le_pow₀ hd))))

theorem costly_columns (hn : 2≤n) (hl : l≤n) (hd : 1≤D) (he : 0≤E) :
    1 + (l:ℝ)*((l * (D^n)^3)^2 * Real.exp (n*E)) ≤
      Real.exp ((n:ℝ)*(4+6*D+E)) := by
  have hd' := zero_le_one.trans hd
  have hp := one_le_mul_of_one_le_of_one_le (room_ge hn hd)
    (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) he))
  rw [mul_add (n:ℝ) (4+6*D) E,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (scale_room hn hd) (by positivity))
  calc
    _ ≤ 1 + (n:ℝ)*((n * (D^n)^3)^2 * Real.exp (n*E)) := by gcongr
    _ ≤ _ := by unfold room;linarith only [hp]

theorem fixed_columns (hn : 2≤n) (hl : l≤n) (hr : r≤n) :
    (2:ℝ)^l * (1+(l:ℝ)*r)^l ≤ ((n:ℝ)^4)^n := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1:ℝ)≤n := by linarith
  rw [←mul_pow]
  apply le_trans _ (pow_le_pow_right₀ (one_le_pow₀ hq) hl)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 2 * (1 + (n:ℝ)*n) := by gcongr
    _ ≤ ((n:ℝ)^2) * (n:ℝ)^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hp 2
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))]
    _ = _ := by ring

def overhead (n k : ℕ) (D E : ℝ) :=
  4*(Real.log n / (n:ℝ)) + ((k:ℝ)/n)*(4+6*D+E)

theorem loss_bound (hn : 2≤n) (hl : l≤n) (hr : r≤n) (hd : 1≤D) (he : 0≤E) :
    loss D n l k r (Real.exp (n*E)) ≤ Real.exp ((n:ℝ)^2*overhead n k D E) := by
  have hp : (0:ℝ)<n := by positivity
  have hd' := zero_le_one.trans hd
  unfold loss
  rw [mul_comm _ ((1+(l:ℝ)*r)^l),←mul_assoc]
  apply (mul_le_mul (fixed_columns hn hl hr)
    (pow_le_pow_left₀ (by positivity) (costly_columns hn hl hd he) k)
    (by positivity) (by positivity)).trans
  rw [←Real.exp_natCast_mul, ←Real.exp_log (show (0:ℝ)<((n:ℝ)^4)^n by positivity),
    Real.log_pow,Real.log_pow,←Real.exp_add]
  apply le_of_eq
  congr 1
  unfold overhead
  push_cast
  field_simp

end Fekete

end Directions
