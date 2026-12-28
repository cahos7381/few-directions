module

public import Directions.Conic.FormSign

/-!
# The two disjoint product intervals for antipodal runs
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


theorem paired_labels (hu : ‖g‖=1) (hd : Distinct (g^2) (p+q-1))
    (hq : 2≤q) (hl : q≤p) :
    products (twinSet g (-1) p q)=innerRun g 1 p ∪ tile g (-1) (p+q-1) := by
  have ha : UnitSet (twinSet g (-1) p q) := paired_unit hu
  have hz := unit_ne hu
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz',he,rfl⟩ := (mem_products ha).mp hx
    apply mem_union.mpr
    rcases mem_twinSet.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
      rcases mem_twinSet.mp hz' with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · have hij : i≠j := fun h => he (by rw [h])
      exact .inl (mem_first.mpr ⟨i+j,by omega,by omega,pow_add ..⟩)
    · exact .inr (mem_tile.mpr ⟨i+j,by omega,by rw [pow_add,mul_left_comm]⟩)
    · exact .inr (mem_tile.mpr ⟨i+j,by omega,by rw [pow_add,mul_assoc]⟩)
    have hij : i≠j := fun h => he (by rw [h])
    exact .inl (mem_first.mpr ⟨i+j,by omega,by omega,by simp [pow_add]⟩)
  apply union_subset
  · apply inner_label ha (by omega) _ (hd.weaken.card hz (by omega)) one_ne_zero
    intro i hi
    exact mem_twinSet.mpr (.inl ⟨_,hi,(one_mul _).symm⟩)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,k,hk,rfl⟩ := middle_sum (by omega : 0<p) (by omega : 0<q) hi
  exact (mem_products ha).mpr ⟨_,mem_twinSet.mpr (.inl ⟨j,hj,rfl⟩),_,
    mem_twinSet.mpr (.inr ⟨k,hk,rfl⟩),hd.sign hz (by omega) (by omega),
    by rw [pow_add,mul_left_comm]⟩

theorem paired_count (hu : ‖g‖=1) (hd : Distinct (g^2) (p+q-1))
    (hq : 2≤q) (hl : q≤p) (ht : p≤q+1) :
    (products (twinSet g (-1) p q)).card=(2*p-3)+(p+q-1) := by
  have hz := unit_ne hu
  rw [paired_labels hu hd hq hl,card_union_of_disjoint]
  · rw [innerRun,tile_size hd.weaken hz (by simpa using hz) (by omega),
      tile_size hd.weaken hz (neg_ne_zero.mpr one_ne_zero) le_rfl]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ht',rfl⟩ := mem_first.mp hx
  obtain ⟨j,hj,h⟩ := mem_tile.mp hy
  exact hd.sign hz (by omega) hj h.symm

end Turn.Shapes

end Directions
