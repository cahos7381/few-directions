module

public import Lift30.Background.Structure.BorderFullRows

/-!
# An exact interval formula for the labels of two ordinary rows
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


structure Layout (g : ℂ) (p q r N : ℕ) : Prop where
  long : 3≤p
  short : 2≤q
  lower : q≤p
  upper : p≤q+1
  space : p+q+r≤N
  prim : IsPrimitiveRoot g N

def occupied (p q r j : ℕ) :=
  (1≤j ∧ j≤2*p-3) ∨ (p+r≤j ∧ j≤p+r+(p+q)-2) ∨
    (2*(p+r)+1≤j ∧ j≤2*(p+q+r)-3)

theorem Layout.positive (o : Layout g p q r N) : 0<N := by
  have := o.space
  have := o.long
  omega

theorem Layout.root (o : Layout g p q r N) : block g p q r⊆roots N := by
  intro x hx
  rcases mem_block.mp hx with ⟨i,-,rfl⟩|⟨j,-,rfl⟩ <;>
    exact power_root o.positive o.prim.pow_eq_one _

theorem Layout.unit (o : Layout g p q r N) : UnitSet (block g p q r) :=
  fun _ hx => roots_unit o.positive (o.root hx)

theorem Layout.apart (o : Layout g p q r N) (hi : i<p) (hj : j<q) :
    g^i≠g^(p+r)*g^j := by
  rw [←pow_add]
  intro h
  have := o.space
  have := (large_step o.prim le_rfl).inj (o.prim.ne_zero o.positive.ne') (by omega) (by omega) h
  omega

theorem Layout.size (o : Layout g p q r N) :
    (block g p q r).card=p+q := by
  have hd := large_step o.prim le_rfl
  have hz := o.prim.ne_zero o.positive.ne'
  have := o.space
  change (arc g p ∪ tile g (g^(p+r)) q).card=p+q
  rw [card_union_of_disjoint,hd.card hz (by omega),tile_size hd hz (pow_ne_zero _ hz) (by omega)]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,h⟩ := mem_tile.mp hy
  exact o.apart hi hj h.symm

theorem Layout.labels (o : Layout g p q r N) :
    x∈products (block g p q r) ↔ ∃ j, occupied p q r j ∧ g^j=x := by
  have hs := o.space
  have hl := o.long
  have hh := o.short
  have hd := large_step o.prim le_rfl
  have hz := o.prim.ne_zero o.positive.ne'
  rw [mem_products o.unit]
  constructor
  · rintro ⟨y,hy,z,hz',he,rfl⟩
    rcases mem_block.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
      rcases mem_block.mp hz' with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · have h : i≠j := fun h => he (by rw [h])
      exact ⟨i+j,.inl ⟨by omega,by omega⟩,pow_add ..⟩
    · exact ⟨i+(p+r+j),.inr (.inl ⟨by omega,by omega⟩),pow_add ..⟩
    · exact ⟨p+r+i+j,.inr (.inl ⟨by omega,by omega⟩),pow_add ..⟩
    have h : i≠j := fun h => he (by rw [h])
    exact ⟨p+r+i+(p+r+j),.inr (.inr ⟨by omega,by omega⟩),pow_add ..⟩
  rintro ⟨j,(⟨hj,ht⟩|⟨hj,ht⟩|⟨hj,ht⟩),rfl⟩
  · obtain ⟨i,hi,k,hk,he,h⟩ := inner_sum (by omega : 2≤p) hj ht
    exact ⟨_,mem_block.mpr (.inl ⟨_,hi,rfl⟩),_,mem_block.mpr (.inl ⟨_,hk,rfl⟩),
      fun e => he (hd.inj hz (by omega) (by omega) e),by rw [←pow_add,h]⟩
  · obtain ⟨i,hi,k,hk,h⟩ := middle_sum (by omega : 0<p) (by omega : 0<q)
      (by omega : j-(p+r)<p+q-1)
    exact ⟨_,mem_block.mpr (.inl ⟨_,hi,rfl⟩),_,mem_block.mpr (.inr ⟨_,hk,rfl⟩),
      fun e => by have := hd.inj hz (by omega) (by omega) e;omega,
      by rw [←pow_add,show i+(p+r+k)=j by omega]⟩
  obtain ⟨i,hi,k,hk,he,h⟩ := inner_sum hh (by omega : 1≤j-2*(p+r)) (by omega)
  exact ⟨_,mem_block.mpr (.inr ⟨_,hi,rfl⟩),_,mem_block.mpr (.inr ⟨_,hk,rfl⟩),
    fun e => by have := hd.inj hz (by omega) (by omega) e;omega,
    by rw [←pow_add,show p+r+i+(p+r+k)=j by omega]⟩

end Turn.Margin

end Directions
