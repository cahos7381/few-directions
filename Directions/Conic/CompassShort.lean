module

public import Directions.Conic.CompassCos

/-!
# The small-step window and a preliminary bound at the other end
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

theorem high_one_iff (hg : ‖g‖=1) (ha : 0<angle g) (hb : angle g<pi) (hk : 1≤k) :
    High g k 1 ↔ ((k:ℝ)+1)*angle g<2*pi := by
  constructor
  · intro h
    apply cos_small ha hb hk
    intro i hi he
    have hh := h i (by omega) he (by omega)
    rw [pow_real hg,pow_one] at hh
    rwa [cos_angle hg]
  intro h i hi he hn
  rw [pow_real hg,pow_one,←cos_angle hg]
  have hl : (i:ℝ)≤k := by exact_mod_cast he
  have hx : 1<(i:ℝ) := by exact_mod_cast (show 1< i by omega)
  have hh := mul_le_mul_of_nonneg_right hl ha.le
  have hh' := mul_lt_mul_of_pos_right hx ha
  rw [cos_inner ha.le hb.le (by positivity) (by linarith)]
  constructor <;> linarith

theorem opposite_short (hg : ‖g‖=1) (ha : 0<angle g) (hb : angle g<pi)
    (he : g.re<(g^2).re) : 0<pi-angle g ∧ 2*(pi-angle g)<pi := by
  have h : Real.cos (angle g)<Real.cos (2*angle g) := by
    rw [cos_angle hg,←Nat.cast_ofNat (R:=ℝ) (n:=2),←pow_real hg]
    exact he
  have := ((cos_outer ha.le hb.le (by positivity) (by linarith)).mp h).resolve_left (by linarith)
  constructor <;> linarith

end Turn.Shapes

end Directions
