module

public import Lift30.Background.Structure.BorderPathMissing

/-!
# Products for two antipodal runs shifted by one step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}

theorem offset_sign (hg : g≠0) (hd : Distinct (g^2) n) (hi : i<n) (hj : j+1<n) :
    g^i≠-g*g^j := by
  rw [neg_mul,←pow_succ',←neg_one_mul]
  exact hd.sign hg hi hj

theorem staggered_count (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    (staggered g q).card=2*q := by
  have hz := unit_ne hg
  rw [staggered,twinSet,card_union_of_disjoint]
  · rw [card_image_of_injective _ (mul_right_injective₀ (neg_ne_zero.mpr hz)),
      hd.weaken.card hz (by omega),two_mul]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,he⟩ := mem_tile.mp hy
  exact offset_sign hz hd (by omega) (by omega) he.symm

theorem staggered_labels (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    products (staggered g q)=innerRun g 1 (q+1) ∪ tile g (-g) (2*q-1) := by
  have ha : UnitSet (staggered g q) := staggered_unit hg
  have hz := unit_ne hg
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
    exact .inl (mem_first.mpr ⟨2+(i+j),by omega,by omega,by
      rw [pow_add,pow_add];ring⟩)
  apply union_subset
  · intro x hx
    obtain ⟨i,hi,hl,rfl⟩ := mem_first.mp hx
    by_cases h : i ≤ 2*q-3
    · refine inner_label ha (by omega : 2≤q) ?_ (hd.weaken.card hz (by omega)) one_ne_zero
        (mem_first.mpr ⟨i,hi,h,rfl⟩)
      intro j hj
      exact mem_twinSet.mpr (.inl ⟨_,hj,(one_mul _).symm⟩)
    refine inner_label ha (by omega : 2≤q) ?_ (hd.weaken.card hz (by omega)) (neg_ne_zero.mpr hz)
      (mem_innerRun.mpr ⟨i-2,by omega,by omega,by rw [neg_sq,←pow_add,Nat.add_sub_of_le (by omega)]⟩)
    intro j hj
    exact mem_twinSet.mpr (.inr ⟨_,hj,rfl⟩)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,k,hk,rfl⟩ := middle_sum (by omega : 0<q) (by omega : 0<q) (show i<q+q-1 by omega)
  exact (mem_products ha).mpr ⟨_,mem_twinSet.mpr (.inl ⟨j,hj,rfl⟩),_,
    mem_twinSet.mpr (.inr ⟨k,hk,rfl⟩),offset_sign hz hd (by omega) (by omega),
    by rw [pow_add,mul_left_comm]⟩

theorem staggered_total (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    (products (staggered g q)).card=4*q-2 := by
  have hz := unit_ne hg
  rw [staggered_labels hg hq hd,card_union_of_disjoint]
  · rw [innerRun,tile_size hd.weaken hz (by simpa using hz) (by omega),
      tile_size hd.weaken hz (neg_ne_zero.mpr hz) (by omega)]
    omega
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ht,rfl⟩ := mem_first.mp hx
  obtain ⟨j,hj,h⟩ := mem_tile.mp hy
  exact offset_sign hz hd (by omega) (by omega) h.symm

end Turn.Margin

end Directions
