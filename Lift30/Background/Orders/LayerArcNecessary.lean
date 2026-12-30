module

public import Lift30.Background.Orders.LayerArcMiddle

/-!
# A necessary angular condition independent of orientation and the choice of lift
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


theorem Stack.strict (o : Stack g h k) (hp : 1≤ i) (hi : i<k) (hne : i≠1)
    (ha : angle (g^h)≤angle ((g^h)^i)) : ((g^h)^i).re<(g^h).re := by
  have hu : ‖(g^h)^i‖=1 := by rw [norm_pow,o.norm,one_pow]
  have hz := pow_ne_zero h o.nonzero
  apply lt_of_le_of_ne (re_le_of_angle o.norm hu ha)
  intro he
  rcases (cos_iff hu o.norm).mp he with he|he
  · exact hne (o.distinct.inj hz (by omega) (by omega) (he.trans (pow_one _).symm))
  exact o.distinct (i+1) (by omega) (by omega) (by rw [pow_succ,he,inv_mul_cancel₀ hz])

theorem Stack.high_iff (o : Stack g h k) :
    High (g^h) (k-1) 1 ↔ (k:ℝ)*angle (g^h)<2*pi := by
  have hk := o.width
  obtain ⟨ha,hb⟩ := o.distinct.range o.norm (by omega)
  rw [high_one_iff o.norm ha hb (by omega),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]

theorem Stack.limit (o : Stack g h k) (hs : s^h=(g^h)^(k-1))
    (ht : t∈products (layers g h k)) (hn : Near (products (layers g h k)) s t)
    (hj : t^h=(g^h)^(k-2) ∨ t^h=(g^h)^(k-1) ∨ t^h=(g^h)^k) :
    (k:ℝ)*angle (g^h)<2*pi := by
  have hq := o.off_center hs ht hn hj
  have hk := o.width
  have hh := o.pos
  have hu := prod_unit o.model.unit
  have hf := (o.label (s:=s)).mpr ⟨k-1,by omega,hs⟩
  have hx : ‖t/s‖=1 := by rw [norm_div,hu _ ht,hu _ hf,div_one]
  have hb : angle (g^h)≤h*angle (t/s) := by
    have ha := angle_raise hx h
    rcases hq with he|he
    · rwa [he] at ha
    rwa [he,angle_inv o.norm] at ha
  apply o.high_iff.mp
  intro i hi hl he
  rw [pow_one]
  apply o.strict hi (by omega) he
  have hd := o.nearest hs ht hn hi (by omega)
  rw [le_div_iff₀ (by positivity),mul_comm] at hd
  exact hb.trans hd

theorem Stack.side (o : Stack g h k) (hs : s^h=(g^h)^(k-1))
    (ht : t∈products (layers g h k)) (hn : Near (products (layers g h k)) s t)
    (hj : t^h=(g^h)^(k-2) ∨ t^h=(g^h)^(k-1) ∨ t^h=(g^h)^k) :
    tally (layers g h k) s+tally (layers g h k) t ≤ 2*(k*h)-h ∧
      (k:ℝ)*angle (g^h)<2*pi := by
  refine ⟨?_,o.limit hs ht hn hj⟩
  have hk := o.width
  have ht' : tally (layers g h k) t ≤ (k-1)*h := by
    rcases hj with he|he|he
    · have := o.tally_le (by omega) he
      rwa [show span k (k-2)=k-1 by unfold span;omega] at this
    · exact (o.separate hs ht hn he).elim
    have := o.tally_le (by omega) he
    rwa [show span k k=k-1 by unfold span;omega] at this
  have hs' := o.cost s
  rw [Nat.sub_mul,one_mul] at ht'
  have hv := Nat.mul_le_mul_right h hk
  omega

theorem Stack.short_pair (o : Stack g h k)
    (hs : s∈products (layers g h k)) (ht : t∈products (layers g h k))
    (hn : Near (products (layers g h k)) s t)
    (hl : (2*k-2)*h<tally (layers g h k) s+tally (layers g h k) t) :
    tally (layers g h k) s+tally (layers g h k) t ≤ 2*(k*h)-h ∧
      (k:ℝ)*angle (g^h)<2*pi := by
  obtain ⟨i,hi,he⟩ := o.label.mp hs
  obtain ⟨j,hj,hf⟩ := o.label.mp ht
  rcases o.central hi hj he hf hl with ⟨rfl,hj⟩|⟨rfl,hi⟩
  · exact o.side he ht hn (by rcases hj with rfl|rfl|rfl <;> simp [hf])
  rw [add_comm]
  exact o.side hf hs (hn.reverse (prod_unit o.model.unit) hs ht)
    (by rcases hi with rfl|rfl <;> simp [he])

theorem Stack.short (o : Stack g h k) (hj : j<2*h)
    (ha : Attained (layers g h k) j) :
    h+h%2≤j ∧ (k:ℝ)*angle (g^h)<2*pi := by
  have hk := o.width
  have hp := Nat.mul_le_mul_right h hk
  have hc := ha.extract o.model.unit (by rw [o.size];omega)
  have hev := Nat.even_iff.mp (cert_even o.model.unit hc)
  obtain ⟨s,hs,t,ht,hst,hf,hv⟩ := hc
  rw [o.size] at hv
  obtain ⟨hq,hl⟩ := o.short_pair hs ht ⟨hst,hf⟩
    (by rw [Nat.sub_mul,mul_assoc];omega)
  exact ⟨by omega,hl⟩

end Turn.Wheel

end Directions
