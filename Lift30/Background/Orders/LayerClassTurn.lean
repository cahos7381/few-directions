module

public import Lift30.Background.Orders.LayerClassSpin
public import Lift30.Background.Orders.LayerArcSetup

/-!
# Projecting rotations of all roots in each layer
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

open Turn.Neck


theorem Stack.big (o : Stack g h k) : 5≤(layers g h k).card := by
  rw [o.size]
  have := Nat.mul_le_mul o.width o.depth
  omega

theorem Stack.inverse (o : Stack g h k) : Stack g⁻¹ h k := by
  refine ⟨by rw [norm_inv,o.unit,inv_one],?_,o.width,o.depth⟩
  rw [inv_pow]
  exact o.distinct.inv

theorem Stack.flip (o : Stack g h k) : (layers g h k)⁻¹=layers g⁻¹ h k := by
  ext x
  rw [mem_inv',layer_index o.pos o.nonzero,layer_index o.pos o.inverse.nonzero,inv_pow,inv_pow]
  simp only [inv_pow,inv_eq_iff_eq_inv]

theorem Stack.reflect (o : Stack g h k) :
    shift (g^(k-1)) (layers g h k)⁻¹=layers g h k := by
  apply eq_of_subset_of_card_le _ (by rw [shift_size (pow_ne_zero _ o.nonzero),card_inv])
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  have hh := o.pos
  have hq := pow_ne_zero h o.nonzero
  rw [o.flip,layer_index hh o.inverse.nonzero,inv_pow] at hy
  obtain ⟨i,hi,he⟩ := hy
  rw [layer_index hh o.nonzero]
  exact ⟨k-1-i,by omega,by
    rw [mul_pow,he,inv_pow,←pow_mul g (k-1),mul_comm _ h,pow_mul]
    exact (pow_sub₀ _ hq (show i≤k-1 by omega)).symm⟩

theorem Stack.projects (o : Stack g h k) (p : Stack w h k)
    (he : shift z (layers g h k)=layers w h k) :
    ∀ i<k, z^h*(g^h)^i∈arc (w^h) k := by
  intro i hi
  have hx : g^i∈layers g h k :=
    mem_layers.mpr ⟨_,hi,_,one_mem_roots o.pos,mul_one _⟩
  have ht := he.subset (mem_shift.mpr ⟨_,hx,rfl⟩)
  obtain ⟨j,hj,hj'⟩ := (layer_index p.pos p.nonzero).mp ht
  rw [mul_pow,←pow_mul,mul_comm i h,pow_mul] at hj'
  exact mem_arc.mpr ⟨j,hj,hj'.symm⟩

end Turn.Wheel

end Directions
