module

public import Addenda.Results.JamisonOddSpan

/-!
# Index set of a shortened punctured polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

def marked (q e i : ℕ) :=
  (i%2=0 ∧ i≤2*q) ∨ (i%2=1 ∧ 2*e+3≤ i ∧ i≤2*(q+e)+1)

theorem marked_bound (hi : marked q e i) : i≤2*(q+e)+1 := by unfold marked at hi;omega

theorem in_trim : x∈trim w q e ↔ ∃ i, marked q e i ∧ w^i=x := by
  rw [trim,mem_twinSet]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨2*i,.inl ⟨by omega,by omega⟩,pow_mul ..⟩
    exact ⟨2*e+3+2*i,.inr ⟨by omega,by omega,by omega⟩,by rw [pow_add,pow_mul]⟩
  rintro ⟨i,⟨hi,h⟩|⟨hi,h,hl⟩,rfl⟩
  · exact .inl ⟨i/2,by omega,by rw [←pow_mul,show 2*(i/2)=i by omega]⟩
  exact .inr ⟨(i-(2*e+3))/2,by omega,by rw [←pow_mul,←pow_add,
    show 2*e+3+2*((i-(2*e+3))/2)=i by omega]⟩

theorem Piece.index (o : Piece w q e N) (hi : i<N) :
    w^i∈trim w q e ↔ marked q e i := by
  rw [in_trim]
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,hh⟩
  have := o.host
  have := o.start
  have := marked_bound hj
  rwa [o.long.inj o.nz (by omega) hi hh] at hj

theorem Piece.host_bound (o : Piece w q e N) : N%2=1 ∨ 4*(q+e)+2<N := by
  have hn := o.host
  have hq := o.start
  obtain ⟨i,hi,-⟩ := key_of_step (by omega : 3≤N) o.step
  obtain ⟨-,hl,-,hh⟩ := hole_key.mp hi
  by_cases h : N%2=1
  · exact .inl h
  have := Nat.mul_le_mul_left (2*(q+e)+1) (show 2≤N-2*i by omega)
  exact .inr (by omega)

end Turn.Span

end Directions
