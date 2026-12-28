module

public import Directions.Conic.GateRealize

/-!
# Counting endpoints in a fixed sum of two truncated intervals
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


def crossIdx (p q r : ℕ) := (range p).filter fun i => ∃ j<q, i+j=r

def innerIdx (p r : ℕ) := (range p).filter fun i => ∃ j<p, i≠j ∧ i+j=r

def width (p q r : ℕ) := min p (r+1)-(r+1-q)

def teeth (p r : ℕ) := width p p r-(if r%2=0 ∧ r<2*p then 1 else 0)

theorem mem_crossIdx : i∈crossIdx p q r ↔ i<p ∧ ∃ j<q, i+j=r := by
  simp only [crossIdx,mem_filter,mem_range]

theorem mem_innerIdx : i∈innerIdx p r ↔ i<p ∧ ∃ j<p, i≠j ∧ i+j=r := by
  simp only [innerIdx,mem_filter,mem_range]

theorem cross_size (p q r : ℕ) : (crossIdx p q r).card=width p q r := by
  have he : crossIdx p q r=Ico (r+1-q) (min p (r+1)) := by
    ext i
    rw [mem_crossIdx,mem_Ico]
    constructor
    · rintro ⟨hi,j,hj,rfl⟩
      omega
    intro hi
    exact ⟨by omega,r-i,by omega,by omega⟩
  rw [he,Nat.card_Ico];rfl

theorem inner_size (p r : ℕ) : (innerIdx p r).card=teeth p r := by
  unfold teeth
  split
  next hr =>
    have he : innerIdx p r=(crossIdx p p r).erase (r/2) := by
      ext i
      rw [mem_innerIdx,mem_erase,mem_crossIdx]
      constructor
      · rintro ⟨hi,j,hj,hh,h⟩
        exact ⟨by omega,hi,j,hj,h⟩
      rintro ⟨hh,hi,j,hj,h⟩
      exact ⟨hi,j,hj,by omega,h⟩
    rw [he,card_erase_of_mem (mem_crossIdx.mpr ⟨by omega,r/2,by omega,by omega⟩),cross_size]
  next hr =>
    have he : innerIdx p r=crossIdx p p r := by
      ext i
      rw [mem_innerIdx,mem_crossIdx]
      constructor
      · rintro ⟨hi,j,hj,hh,h⟩
        exact ⟨hi,j,hj,h⟩
      rintro ⟨hi,j,hj,h⟩
      exact ⟨hi,j,hj,by omega,h⟩
    rw [he,cross_size,Nat.sub_zero]

end Turn.Shapes

end Directions
