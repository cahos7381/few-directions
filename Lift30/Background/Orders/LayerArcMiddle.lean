module

public import Lift30.Background.Orders.LayerArcAngle
public import Lift30.Background.Orders.LayerArcWindow

/-!
# Every reflected competitor is present around the central layer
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


theorem root_phase (hh : 3≤h) (hx : x∈roots h) (he : x≠1) :
    2*pi/h≤angle x := by
  have hp : 0<h := by omega
  have hm := angle_le_of_re ((base_prim hp).norm'_eq_one hp.ne') (roots_unit hp hx)
    (root_nearest hh hx he)
  rw [←pow_one (Margin.base h),base_angle hp (by omega),Nat.cast_one,mul_one] at hm
  exact hm

theorem Stack.shifted (o : Stack g h k) (hs : s^h=(g^h)^(k-1)) (hi : i<k)
    (he : x^h=(g^h)^i) :
    s*x∈products (layers g h k) ∧ s*x⁻¹∈products (layers g h k) := by
  rw [o.label,o.label,mul_pow,mul_pow,hs,he,inv_pow,he]
  refine ⟨⟨k-1+i,by omega,(pow_add ..).symm⟩,k-1-i,by omega,?_⟩
  exact (pow_sub₀ _ (pow_ne_zero _ o.nonzero) (show i≤k-1 by omega)).symm

theorem Stack.nearest (o : Stack g h k) (hs : s^h=(g^h)^(k-1))
    (ht : t∈products (layers g h k)) (hn : Near (products (layers g h k)) s t)
    (hp : 0< i) (hi : i<k) :
    angle (t/s) ≤ angle ((g^h)^i)/h := by
  let x := liftAngle ((g^h)^i) h
  have hu := prod_unit o.model.unit
  have hx : ‖x‖=1 := lift_norm _ _
  have he : x^h=(g^h)^i := lift_power (by rw [norm_pow,o.norm,one_pow]) o.pos
  have hf := (o.label (s:=s)).mpr ⟨k-1,by omega,hs⟩
  have hz := unit_ne (hu _ hf)
  obtain ⟨ha,hb⟩ := o.shifted hs hi he
  have hh : s*x≠s := by
    intro h
    have h' : x=1 := mul_left_cancel₀ hz (h.trans (mul_one _).symm)
    rw [h',one_pow] at he
    exact o.distinct i hp (by omega) he.symm
  have hc := hn.bound_real hu hf ht ha hh hb
    (by rw [mul_div_cancel_left₀ _ hz,mul_div_cancel_left₀ _ hz,conj_unit hx])
  rw [mul_div_cancel_left₀ _ hz] at hc
  rw [←lift_phase o.pos]
  exact angle_le_of_re (by rw [norm_div,hu _ ht,hu _ hf,div_one]) hx hc

theorem Stack.separate (o : Stack g h k) (hs : s^h=(g^h)^(k-1))
    (ht : t∈products (layers g h k)) (hn : Near (products (layers g h k)) s t) :
    t^h≠(g^h)^(k-1) := by
  intro he
  have hk := o.width
  have hh := o.pos
  have hu := prod_unit o.model.unit
  have hf := (o.label (s:=s)).mpr ⟨k-1,by omega,hs⟩
  have hz := unit_ne (hu _ hf)
  have hm : t/s∈roots h := (mem_roots hh).mpr
    (by rw [div_pow,he,←hs,div_self (pow_ne_zero _ hz)])
  have hl := root_phase o.depth hm (by rw [Ne,div_eq_one_iff_eq hz];exact hn.1.symm)
  have ha := hl.trans (o.nearest hs ht hn (i:=1) (by omega) hk)
  rw [pow_one,div_le_div_iff_of_pos_right (by positivity)] at ha
  have := abs_arg_le_pi (g^h)
  unfold angle at ha
  linarith [Real.pi_pos]

theorem Stack.off_center (o : Stack g h k) (hs : s^h=(g^h)^(k-1))
    (ht : t∈products (layers g h k)) (hn : Near (products (layers g h k)) s t)
    (hj : t^h=(g^h)^(k-2) ∨ t^h=(g^h)^(k-1) ∨ t^h=(g^h)^k) :
    (t/s)^h=g^h ∨ (t/s)^h=(g^h)⁻¹ := by
  have hk := o.width
  have hz := pow_ne_zero h o.nonzero
  rw [div_pow,hs]
  rcases hj with h|h|h
  · right
    rw [h,show k-1=k-2+1 by omega,pow_succ]
    field_simp
  · exact (o.separate hs ht hn h).elim
  left
  rw [h,div_eq_mul_inv,←pow_sub₀ _ hz (show k-1≤k by omega),show k-(k-1)=1 by omega,pow_one]

end Turn.Wheel

end Directions
