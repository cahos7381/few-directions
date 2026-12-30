module

public import Addenda.Configurations.SmallOrderHost

/-!
# Interpretation of a sorted integer grid as marked angular coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

variable [NeZero n]

theorem root_name (ha : A∈indices n N) (he : P=A.image (Residue.vertex N))
    (ho : 1∈P) : ∃ e : Fin n ≃ P,same 0 (frac n N A) (anchor ho) (angles P) e := by
  obtain ⟨hs,hc,h₀⟩ := mem_indices.mp ha
  have hu : UnitSet P := by rw [he];exact Residue.unit_image N A
  have hv (i : Fin n) : Residue.vertex N (pos n A i)∈P := by
    rw [he]
    exact mem_image_of_mem _ (pos_mem ha i)
  let g : Fin n → P := fun i => ⟨_,hv i⟩
  have hi : Function.Injective g := by
    intro i j h
    exact (pos_mono ha).injective (Residue.inject hs (pos_mem ha i) (pos_mem ha j)
      (congrArg Subtype.val h))
  have ht : Fintype.card (Fin n)=Fintype.card P := by
    rw [Fintype.card_fin,Fintype.card_coe,he,card_image_of_injOn (Residue.inject hs),hc]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,ht⟩)
  have hb (i : Fin n) : Copy.point (frac n N A i)=(e i).val := rfl
  have hh : frac n N A=angles P ∘ e := by
    ext i
    exact (point_iff ((frac_normal ha).2 i) ((Ranging.normal ho).2 (e i))).mp
      ((hb i).trans (read_angle hu (e i)).symm)
  refine ⟨e,Subtype.ext ?_,by rw [hh];exact fun _ _ _ _ _ _ => Iff.rfl⟩
  rw [←hb,(frac_normal ha).1,point_zero]
  rfl

theorem eligible_spectrum (hn : 5≤n) (ha : A∈indices n N) (he : eligible m k N A) :
    AngleSieve.spectrum 0 (frac n N A)⊆{M | Realized n m k M} := by
  obtain ⟨P,F,⟨hc,hq,hx,hr⟩,hv⟩ := host_of_eligible ha he
  have hu : UnitSet (P.image F) := by rw [hv];exact Residue.unit_image N A
  have ho : 1∈P.image F := by
    rw [hv]
    exact (Residue.root_iff_zero (denominator ha) (mem_indices.mp ha).1).mpr
      (mem_indices.mp ha).2.2
  obtain ⟨_,ht⟩ := root_name ha hv ho
  rw [ht.eq,←data_orders,←hc]
  exact into_orders (gap_stable ..) hr ⟨hq.general,hx⟩ (by omega) hu ho

end Turn.SmallOrders

end Directions
