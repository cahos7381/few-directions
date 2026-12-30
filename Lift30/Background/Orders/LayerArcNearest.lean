module

public import Lift30.Background.Orders.LayerArcNecessary

/-!
# Nearest-label comparisons from the projected angular inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


theorem Stack.minimum_phase (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hi : 1≤ i) (hl : i≤k-1) :
    angle (g^h)≤angle ((g^h)^i) := by
  by_cases he : i=1
  · rw [he,pow_one]
  have ht := o.high_iff.mpr ha i hi hl he
  rw [pow_one] at ht
  exact angle_le_of_re o.norm (by rw [norm_pow,o.norm,one_pow]) ht.le

theorem Stack.compare (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hs : s^h=(g^h)^(k-1)) (hz : z∈products (layers g h k)) (hne : z≠s) :
    angle (g^h)/h ≤ angle (z/s) := by
  have hh := o.pos
  have hk := o.width
  have hu := prod_unit o.model.unit
  have hf := (o.label (s:=s)).mpr ⟨k-1,by omega,hs⟩
  have hx := unit_ne (hu _ hf)
  have hb : ‖z/s‖=1 := by rw [norm_div,hu _ hz,hu _ hf,div_one]
  have hm := angle_raise hb h
  rw [div_pow,hs] at hm
  obtain ⟨i,hi,he⟩ := o.label.mp hz
  have hn := pow_ne_zero h o.nonzero
  by_cases hj : i=k-1
  · have hc : z/s∈roots h := (mem_roots hh).mpr
      (by rw [div_pow,he,hj,←hs,div_self (pow_ne_zero _ hx)])
    apply le_trans _ (root_phase o.depth hc (by rw [Ne,div_eq_one_iff_eq hx];exact hne))
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_arg_le_pi _).trans (by linarith [Real.pi_pos])
  rw [div_le_iff₀ (by positivity),mul_comm]
  rw [he,div_eq_mul_inv] at hm
  apply le_trans _ hm
  by_cases hb' : k-1≤ i
  · rw [←pow_sub₀ _ hn hb']
    exact o.minimum_phase ha (by omega) (by omega)
  rw [show (g^h)^i*((g^h)^(k-1))⁻¹=((g^h)^(k-1-i))⁻¹ by
    rw [pow_sub₀ _ hn (show i≤k-1 by omega),mul_inv,inv_inv,mul_comm]]
  rw [angle_inv (by rw [norm_pow,o.norm,one_pow])]
  exact o.minimum_phase ha (by omega) (by omega)

theorem Stack.near (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hs : s^h=(g^h)^(k-1)) (ht : t∈products (layers g h k))
    (hne : s≠t) (he : angle (t/s)=angle (g^h)/h) :
    Near (products (layers g h k)) s t := by
  have hk := o.width
  have hf := (o.label (s:=s)).mpr ⟨k-1,by omega,hs⟩
  have hu := prod_unit o.model.unit
  apply near_of_max hu hf ht hne
  intro z hz hn
  exact re_le_of_angle (by rw [norm_div,hu _ ht,hu _ hf,div_one])
    (by rw [norm_div,hu _ hz,hu _ hf,div_one]) (he.trans_le (o.compare ha hs hz hn))

end Turn.Wheel

end Directions
