module

public import Lift30.Background.Structure.BorderFullSpectrum

/-!
# The unique long gap identifies the two extreme vertices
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


structure Short (g : ℂ) (p q r N : ℕ) : Prop extends Layout g p q r N where
  full : N+2=2*(p+q)
  lo : 1≤r
  hi : r+2≤q

def starts (A : Finset ℂ) (g : ℂ) (p : ℕ) (x : ℂ) : Prop :=
  ∀ y∈A, ∀ j, 1≤j → j≤p → y*g^j≠x

def endsAt (A : Finset ℂ) (g : ℂ) (p : ℕ) (x : ℂ) : Prop :=
  ∀ y∈A, ∀ j, 1≤j → j≤p → x*g^j≠y

theorem Short.bounds (o : Short g p q r N) :
    p+q+r-1+p<N ∧ r+1≤p ∧ 1≤r := by
  have := o.full
  have := o.short
  have := o.long
  have := o.lower
  have := o.lo
  have := o.hi
  omega

theorem Short.edges (o : Short g p q r N) :
    1∈block g p q r ∧ g^(p+q+r-1)∈block g p q r := by
  have := o.long
  have := o.short
  exact ⟨mem_block.mpr (.inl ⟨0,by omega,pow_zero _⟩),
    mem_block.mpr (.inr ⟨q-1,by omega,by rw [show p+r+(q-1)=p+q+r-1 by omega]⟩)⟩

theorem Short.left_clear (o : Short g p q r N) : starts (block g p q r) g p 1 := by
  have := o.bounds
  have := o.short
  intro y hy j hj ht
  rcases mem_block.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> rw [←pow_add] <;>
    exact o.prim.pow_ne_one_of_pos_of_lt (by omega) (by omega)

theorem Short.right_clear (o : Short g p q r N) :
    endsAt (block g p q r) g p (g^(p+q+r-1)) := by
  have := o.bounds
  have := o.short
  have hd := large_step o.prim le_rfl
  have hz := o.prim.ne_zero o.positive.ne'
  intro y hy j hj ht h
  rw [←pow_add] at h
  rcases mem_block.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    have := hd.inj hz (by omega) (by omega) h <;> omega

theorem Short.left_unique (o : Short g p q r N) (hx : x∈block g p q r)
    (h : starts (block g p q r) g p x) : x=1 := by
  have := o.bounds
  have := o.long
  have := o.lower
  rcases mem_block.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · by_cases he : i=0
    · rw [he,pow_zero]
    exact (h _ o.edges.1 i (by omega) (by omega) (one_mul _)).elim
  by_cases he : i=0
  · exact (h _ (mem_block.mpr (.inl ⟨p-1,by omega,rfl⟩)) (r+1) (by omega) (by omega)
      (by rw [←pow_add,show p-1+(r+1)=p+r+i by omega])).elim
  exact (h _ (mem_block.mpr (.inr ⟨0,by omega,rfl⟩)) i (by omega) (by omega)
    (by rw [←pow_add,add_zero])).elim

theorem Short.right_unique (o : Short g p q r N) (hx : x∈block g p q r)
    (h : endsAt (block g p q r) g p x) : x=g^(p+q+r-1) := by
  have := o.bounds
  have := o.long
  have := o.short
  have := o.lower
  rcases mem_block.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · by_cases he : i=p-1
    · exact (h _ (mem_block.mpr (.inr ⟨0,by omega,rfl⟩)) (r+1) (by omega) (by omega)
        (by rw [←pow_add,show i+(r+1)=p+r+0 by omega])).elim
    exact (h _ (mem_block.mpr (.inl ⟨i+1,by omega,rfl⟩)) 1 (by omega) (by omega)
      (by rw [←pow_add])).elim
  by_cases he : i=q-1
  · rw [show p+r+i=p+q+r-1 by omega]
  exact (h _ o.edges.2 (q-1-i) (by omega) (by omega)
    (by rw [←pow_add,show p+r+i+(q-1-i)=p+q+r-1 by omega])).elim

end Turn.Margin

end Directions
