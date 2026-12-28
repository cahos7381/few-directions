module

public import Directions.Conic.CompassParity

/-!
# The second-largest step index in an even-size single run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}

open Real (pi)
variable {α β δ : ℝ}

theorem high_two_iff (hg : ‖g‖=1) (ha : 0<angle g) (hb : angle g<pi)
    (hk : 3≤k) (he : k%2=0) :
    High g k 2 ↔ ((k:ℝ)+1)*(pi-angle g)<pi := by
  let α := pi-angle g
  have hp : 0<α := sub_pos.mpr hb
  have h₂ : (g^2).re=Real.cos (2*α) := by
    rw [even_value hg (by decide),Nat.cast_ofNat]
  constructor
  · intro h
    have h₁ := h 1 le_rfl (by omega) (by omega)
    rw [pow_one] at h₁
    have h₃ : 2*α<pi := (opposite_short hg ha hb h₁).2
    have h₄ : ((k-1:ℕ):ℝ)*α+2*α<pi := by
      apply alternating_bound hp (by linarith) h₃
      intro i hi hh
      have hj : i%2=1 := by omega
      have hv := h i (by omega) (by omega) (by omega)
      rwa [odd_value hg hj,h₂] at hv
    rw [Nat.cast_sub (by omega),Nat.cast_one] at h₄
    change ((k:ℝ)+1)*α<pi
    linarith
  change ((k:ℝ)+1)*α<pi → _
  intro h i hi hl hj
  rw [h₂]
  have hh : (i:ℝ)≤k := by exact_mod_cast hl
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_right hh hp.le
  have h₃ := mul_le_mul_of_nonneg_right hk' hp.le
  by_cases ho : i%2=0
  · rw [even_value hg ho]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · change (i:ℝ)*α≤pi;linarith
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 2< i by omega)) hp
  rw [odd_value hg (by omega)]
  have ht : (i:ℝ)+1≤k := by exact_mod_cast (show i+1≤k by omega)
  have h₄ := mul_le_mul_of_nonneg_right ht hp.le
  have hv := Real.cos_lt_cos_of_nonneg_of_le_pi
    (x:=i*α) (y:=pi-2*α) (by positivity) (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at hv
  change -Real.cos (i*α)<_
  linarith

end Turn.Shapes

end Directions
