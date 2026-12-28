module

public import Directions.Conic.CompassEven

/-!
# The opposite extreme in an odd-size single run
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

theorem low_one_iff (hg : ‖g‖=1) (ha : 0<angle g) (hb : angle g<pi)
    (hk : 3≤k) (he : k%2=1) :
    Low g k ↔ (k:ℝ)*(pi-angle g)<pi := by
  let α := pi-angle g
  have hp : 0<α := sub_pos.mpr hb
  have hα : α<pi := sub_lt_self _ ha
  have h₁ : g.re= -Real.cos α := by rw [show α=pi-angle g from rfl,Real.cos_pi_sub,neg_neg,cos_angle hg]
  constructor
  · intro h
    have h₄ : ((k-1:ℕ):ℝ)*α+α<pi := by
      apply alternating_bound hp le_rfl hα
      intro i hi hh
      have hv := h i (by omega) (by omega)
      rw [h₁,even_value hg (by omega)] at hv
      change -Real.cos α<Real.cos (i*α) at hv
      linarith
    rw [Nat.cast_sub (by omega),Nat.cast_one] at h₄
    change (k:ℝ)*α<pi
    linarith
  change (k:ℝ)*α<pi → _
  intro h i hl hj
  rw [h₁]
  have hh : (i:ℝ)≤k := by exact_mod_cast hl
  have h₂ := mul_le_mul_of_nonneg_right hh hp.le
  by_cases ho : i%2=1
  · rw [odd_value hg ho,neg_lt_neg_iff]
    have hi : (1:ℝ)< i := by exact_mod_cast (show 1< i by omega)
    apply Real.cos_lt_cos_of_nonneg_of_le_pi hp.le
    · change (i:ℝ)*α≤pi;linarith
    change α<(i:ℝ)*α
    nlinarith
  rw [even_value hg (by omega),←Real.cos_pi_sub]
  have ht : (i:ℝ)+1≤k := by exact_mod_cast (show i+1≤k by omega)
  have h₄ := mul_le_mul_of_nonneg_right ht hp.le
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (x:=i*α) (by positivity) (by linarith) (by linarith)

end Turn.Shapes

end Directions
