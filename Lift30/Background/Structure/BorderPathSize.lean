module

public import Lift30.Background.Structure.BorderPathPeriods

/-!
# At least six points force full length of the middle interval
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
theorem Ribbon.cross_long (o : Ribbon A g c p q) (hq' : 3≤q) :
    Distinct g (p+q-1) := by
  have hs := o.split
  have hv := o.no_round hs
  have hl := o.len
  have hq := o.short
  have he := o.lower
  intro i hi ht hg
  have hd : Disjoint (innerRun g 1 p) (innerRun g c q) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,-,-,hj⟩ := mem_first.mp hz
    obtain ⟨k,-,-,hk⟩ := mem_innerRun.mp hz'
    exact o.no_square_period hi (by omega) hg (hj.trans hk.symm)
  let Y := tile g c (2*p-2)
  have hy : Y⊆tile g c (p+q-1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_tile.mp hx
    have := o.upper
    exact mem_tile.mpr ⟨_,by omega,rfl⟩
  have hh := o.budget
  have hu := card_le_card (union_subset (hy.trans hh.middle) (union_subset hh.left hh.right))
  rw [card_union_of_disjoint (Disjoint.mono_left hy hs),card_union_of_disjoint hd] at hu
  have hyc : Y.card=2*p-2 := tile_size hv o.nz o.cnz le_rfl
  rw [hyc,innerRun,innerRun,tile_size hv o.nz (by simpa using o.nz) (by omega),
    tile_size hv o.nz (mul_ne_zero (pow_ne_zero _ o.cnz) o.nz) (by omega)] at hu
  have := o.bound
  have hh : p=3 ∧ q=3 ∧ i=4 := by
    have h₁ : 2*p-2 ≤ i := le_of_not_gt (fun h => hv i hi h hg)
    omega
  obtain ⟨rfl,rfl,rfl⟩ := hh
  exact o.quarter hg

theorem Ribbon.all_labels (o : Ribbon A g c p q) :
    products A=tile g c (p+q-1) ∪ (innerRun g 1 p ∪ innerRun g c q) := by
  apply Subset.antisymm _ (union_subset o.budget.middle (union_subset o.budget.left o.budget.right))
  intro x hx
  obtain ⟨y,hy,z,hz,he,rfl⟩ := (mem_products o.unit).mp hx
  rw [o.runs] at hy hz
  rw [mem_union,mem_union]
  rcases mem_twinSet.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases mem_twinSet.mp hz with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · have h : i≠j := fun e => he (by rw [e])
    exact .inr (.inl (mem_first.mpr ⟨i+j,by omega,by omega,pow_add ..⟩))
  · exact .inl (mem_tile.mpr ⟨i+j,by omega,by rw [pow_add,mul_left_comm]⟩)
  · exact .inl (mem_tile.mpr ⟨i+j,by omega,by rw [pow_add,mul_assoc]⟩)
  have h : i≠j := fun e => he (by rw [e])
  exact .inr (.inr (mem_innerRun.mpr ⟨i+j,by omega,by omega,by rw [pow_add,sq,mul_mul_mul_comm]⟩))

theorem Ribbon.width (o : Ribbon A g c p q) (hq : 3≤q) :
    (innerRun g 1 p ∪ innerRun g c q).card=p+q-1 := by
  have he := o.bound
  rw [o.all_labels,card_union_of_disjoint o.split,tile_size (o.cross_long hq) o.nz o.cnz
    le_rfl] at he
  omega

theorem Ribbon.meet (o : Ribbon A g c p q) (hq : 3≤q) :
    ∃ i, 1 ≤ i ∧ i≤2*p-3 ∧ ∃ j, 1 ≤ j ∧ j≤2*q-3 ∧ g^i=c^2*g^j := by
  have hd := o.cross_long hq
  have ht := o.lower
  have hl := o.upper
  have hi : ¬Disjoint (innerRun g 1 p) (innerRun g c q) := by
    intro h
    have he := o.width hq
    rw [card_union_of_disjoint h,innerRun,innerRun,
      tile_size hd o.nz (by simpa using o.nz) (by omega),
      tile_size hd o.nz (mul_ne_zero (pow_ne_zero _ o.cnz) o.nz) (by omega)] at he
    omega
  obtain ⟨z,hz,hh⟩ := not_disjoint_iff.mp hi
  obtain ⟨i,hi,hj,rfl⟩ := mem_first.mp hz
  obtain ⟨j,hk,hv,he⟩ := mem_innerRun.mp hh
  exact ⟨i,hi,hj,j,hk,hv,he.symm⟩

theorem Ribbon.longer (o : Ribbon A g c p q) (hq : 3≤q) :
    Distinct g (p+q) := by
  obtain ⟨i,-,-,j,-,-,he⟩ := o.meet hq
  exact fun _ hi hl hg => o.no_square_period hi (by omega) hg he

end Turn.Margin

end Directions
