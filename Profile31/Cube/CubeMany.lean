/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeMultiplicity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! Many inexpensive increments force a large configuration, even when
the Boolean sum map has collisions. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}

variable [Fintype ι] {v : ι → ℂ}

theorem bits (ha : A.Nonempty) (hs : ∀ i, Step A e (v i)) (he : 4*e≤A.card)
    (hf : Few v) : (Fintype.card ι:ℝ)*log 2 ≤ 4*log A.card := by
  have hu := sum_le_sum (s:=total A v) fun z _ => cloud_edges ha hf z
  rw [←sum_mul,←sum_mul,←Nat.cast_sum,cloud_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  have hh := (mul_le_mul_of_nonneg_right (tally_all hs)
    (show 0≤log 2 by exact log_nonneg (by norm_num))).trans hu
  have hm : 0<(A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hv : 3*(A.card:ℝ) ≤ 4*((A.card-e:ℕ):ℝ) := by
    exact_mod_cast (show 3*A.card≤4*(A.card-e) by omega)
  have hx := mul_le_mul_of_nonneg_left hv
    (show 0≤(Fintype.card ι:ℝ)*2^Fintype.card ι*log 2 by
      exact mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  apply le_of_mul_le_mul_left _ (show 0<2^Fintype.card ι*(A.card:ℝ) by positivity)
  linarith only [hx,hh]

end Cube

open Real

theorem cube_many {ι : Type} [Fintype ι] {A : Finset ℂ} {e : ℕ}
    (v : ι → ℂ) (ha : 2≤A.card) (hs : ∀ i, Step A e (v i)) (he : 4*e≤A.card)
    (hf : ∀ x : ℂ, ((univ.filter fun ε : ι → Bool =>
      (∑ i, if ε i then v i else 0) = x).card)^2 ≤ 2^Fintype.card ι) :
    2^Fintype.card ι ≤ A.card^4 := by
  have hh := Cube.bits (card_pos.mp (by omega)) hs he hf
  have hu : (2:ℝ)^Fintype.card ι ≤ (A.card:ℝ)^4 := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact_mod_cast hh
  exact_mod_cast hu

namespace Cube

end Cube

end ComplexGap

end Directions.Critical
