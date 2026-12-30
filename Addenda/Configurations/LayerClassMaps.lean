module

public import Addenda.Configurations.LayerClassKeys

/-!
# Every allowed reduced index occurs exactly once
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


theorem of_index (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) (hi : i∈indices k r) :
    Stack (liftAngle (Margin.base r^i) h) h k ∧
    (k:ℝ)*angle (Margin.base r^i)<2*pi ∧ IsPrimitiveRoot (Margin.base r^i) r := by
  obtain ⟨-,h₁,h₂⟩ := (index_mem hk).mp hi
  have hp : 0<r := by omega
  have hq := (base_prim hp).pow_of_coprime i h₁
  have ht := Nat.mul_le_mul_right i hk
  refine ⟨⟨lift_norm ..,?_,hk,hh⟩,(test_angle hp (by omega)).mpr h₂,hq⟩
  rw [lift_power (base_unit hp _) (by omega)]
  exact large_step hq hr

theorem maps_index (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) (hi : i∈indices k r) :
    affineClass (polygonStack h k r i)∈smallClasses h k r := by
  obtain ⟨o,ha,hp⟩ := of_index hh hk hr hi
  have ht : (polygonStack h k r i).image (AffineEquiv.refl ℝ ℂ)=
      layers (liftAngle (Margin.base r^i) h) h k := image_id
  have hv := lift_power (base_unit (by omega : 0<r) i) o.pos
  exact ⟨_,o.size,⟨_,_,o,by rw [hv];exact ha,_,ht⟩,
    (o.primitive ht (by omega : 0<r)).mpr (by rw [hv];exact hp),rfl⟩

theorem same_key (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) (hi : i∈indices k r) (hj : j∈indices k r)
    (he : affineClass (polygonStack h k r i)=affineClass (polygonStack h k r j)) : i=j := by
  have hp : 0<r := by omega
  have o := (of_index hh hk hr hi).1
  have p := (of_index hh hk hr hj).1
  have hv := (o.equiv p).mp he
  rw [lift_power (base_unit hp _) o.pos,lift_power (base_unit hp _) p.pos] at hv
  apply same_index hp _ _ ((cos_iff (base_unit hp i) (base_unit hp j)).mpr hv)
  · exact (Nat.mul_le_mul_right _ hk).trans ((index_mem hk).mp hi).2.2.le
  exact (Nat.mul_le_mul_right _ hk).trans ((index_mem hk).mp hj).2.2.le

theorem Stack.onto (o : Stack g h k) (he : P.image F=layers g h k)
    (ha : (k:ℝ)*angle (g^h)<2*pi) (hr : 2*k≤r) (ho : ExactOrder P (h*r)) :
    ∃ i∈indices k r, affineClass (polygonStack h k r i)=affineClass P := by
  have hk := o.width
  have hp : 0<r := by omega
  obtain ⟨i,hi,hv⟩ := o.index ha ((o.primitive he hp).mp ho) hp
  have p := (of_index o.depth hk hr hi).1
  refine ⟨i,hi,Eq.symm ?_⟩
  rw [←affineClass_image F P,he]
  apply (o.equiv p).mpr
  rwa [lift_power (base_unit hp _) o.pos]

theorem class_bij (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) :
    Set.BijOn (fun i => affineClass (polygonStack h k r i))
      ↑(indices k r) (smallClasses h k r) := by
  refine ⟨fun _ hi => maps_index hh hk hr hi,fun _ hi _ hj he => same_key hh hk hr hi hj he,?_⟩
  rintro _ ⟨P,hp,⟨k',g,o,ha,F,he⟩,ho,rfl⟩
  have hh' := (o.record he).1
  have hk' := Nat.eq_of_mul_eq_mul_right o.pos (hh'.symm.trans hp)
  subst k'
  exact o.onto he ha hr ho

theorem class_count (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) :
    (smallClasses h k r).ncard=(indices k r).card := by
  rw [←(class_bij hh hk hr).ncard_eq,Set.ncard_coe_finset]

theorem class_large (ha : (smallClasses h k r).Nonempty) : 2*k≤r := by
  obtain ⟨_,Q,hq,⟨k',g,o,-,F,he⟩,ho,-⟩ := ha
  have hk' := Nat.eq_of_mul_eq_mul_right o.pos ((o.record he).1.symm.trans hq)
  subst k'
  obtain ⟨l,hl,he',-⟩ := (o.order he).mp ho
  rwa [Nat.eq_of_mul_eq_mul_left o.pos he']

end Turn.Wheel

end Directions
