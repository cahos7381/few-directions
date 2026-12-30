module

public import Lift30.Background.Orders.LayerArcSetup

/-!
# Moving away from the central index loses a full layer at a time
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


def span (k i : ℕ) := min k (i+1)-(i+1-k)

theorem Stack.inside (o : Stack g h k) (hi : i<2*k-1) (he : s^h=(g^h)^i)
    (hx : x∈layers g h k) (ha : pairedAt (layers g h k) s x) :
    ∃ j∈Ico (i+1-k) (min k (i+1)), ∃ u∈roots h, g^j*u=x := by
  obtain ⟨y,hy,-,rfl⟩ := ha
  obtain ⟨j,hj,u,hu,rfl⟩ := mem_layers.mp hx
  obtain ⟨l,hl,v,hv,rfl⟩ := mem_layers.mp hy
  rw [mul_pow,mul_pow,mul_pow,(mem_roots o.pos).mp hu,(mem_roots o.pos).mp hv,
    mul_one,mul_one,←pow_mul g j,←pow_mul g l,mul_comm j h,mul_comm l h,
    pow_mul,pow_mul,←pow_add] at he
  have hij := o.distinct.inj (pow_ne_zero h o.nonzero) (by omega) (by omega) he
  exact ⟨j,mem_Ico.mpr (by omega),u,hu,rfl⟩

theorem Stack.tally_le (o : Stack g h k) (hi : i<2*k-1) (he : s^h=(g^h)^i) :
    tally (layers g h k) s ≤ span k i*h := by
  let C := Ico (i+1-k) (min k (i+1)) ×ˢ roots h
  let X := C.image (fun p => g^p.1*p.2)
  have hs : (layers g h k).filter (pairedAt (layers g h k) s)⊆X := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨j,hj,u,hu,rfl⟩ := o.inside hi he ha hb
    exact mem_image.mpr ⟨(j,u),mem_product.mpr ⟨hj,hu⟩,rfl⟩
  have hc : C.card=span k i*h := by unfold C span;rw [card_product,Nat.card_Ico,card_roots o.pos]
  exact (card_le_card hs).trans (card_image_le.trans hc.le)

theorem close_indices (hk : 2≤k)
    (hl : 2*k-2<span k i+span k j) :
    (i=k-1 ∧ (j=k-2 ∨ j=k-1 ∨ j=k)) ∨
    (j=k-1 ∧ (i=k-2 ∨ i=k)) := by
  unfold span at hl
  omega

theorem Stack.central (o : Stack g h k) (hi : i<2*k-1) (hj : j<2*k-1)
    (hs : s^h=(g^h)^i) (ht : t^h=(g^h)^j)
    (hl : (2*k-2)*h<tally (layers g h k) s+tally (layers g h k) t) :
    (i=k-1 ∧ (j=k-2 ∨ j=k-1 ∨ j=k)) ∨
    (j=k-1 ∧ (i=k-2 ∨ i=k)) := by
  apply close_indices o.width
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le h)
  rw [add_mul]
  exact hl.trans_le (Nat.add_le_add (o.tally_le hi hs) (o.tally_le hj ht))

end Turn.Wheel

end Directions
