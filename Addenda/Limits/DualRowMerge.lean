module

public import Addenda.Limits.DualRowMirror

/-!
# Arithmetic of the outer intervals with a common overlap
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.DoubleArc

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise

def ends (g c : ℂ) (p q : ℕ) := innerRun g 1 p ∪ innerRun g c q

theorem regroup (g c : ℂ) (p q : ℕ) :
    bands g c p q=ends g c p q ∪ Shapes.tile g c (p+q-1) := by
  rw [bands,ends,union_right_comm]

theorem merge (h : c^2=g^k) (hp : 2≤p) (hq : 2≤q) (hl : k≤2*p-3)
    (hr : 2*p≤k+2*q) : ends g c p q=Shapes.tile g g (k+2*q-3) := by
  ext x
  rw [ends,mem_union,mem_first,mem_innerRun,mem_tile,h]
  constructor
  · rintro (⟨i,hi,hh,rfl⟩|⟨i,hi,hh,rfl⟩)
    · exact ⟨i-1,by omega,by rw [←pow_succ',Nat.sub_add_cancel hi]⟩
    exact ⟨k+i-1,by omega,by rw [←pow_succ',←pow_add,Nat.sub_add_cancel (by omega)]⟩
  rintro ⟨i,hi,rfl⟩
  rw [←pow_succ']
  by_cases hu : i+1≤2*p-3
  · exact .inl ⟨_,by omega,hu,rfl⟩
  exact .inr ⟨i+1-k,by omega,by omega,by rw [←pow_add,Nat.add_sub_of_le (by omega)]⟩

theorem positive_inj (hd : Distinct g N) (hz : g≠0)
    (h₁ : 1≤ i) (h₂ : i≤N) (h₃ : 1≤j) (h₄ : j≤N) (h : g^i=g^j) : i=j := by
  have hh : g*g^(i-1)=g*g^(j-1) := by
    rw [←pow_succ',←pow_succ',Nat.sub_add_cancel h₁,Nat.sub_add_cancel h₃,h]
  have := hd.inj hz (by omega) (by omega) (mul_left_cancel₀ hz hh)
  omega

theorem middle_out (hd : Distinct g N) (hz : g≠0) (hl : l<e) (hu : e+r≤N+1) :
    Disjoint (Shapes.tile g g l) (Shapes.tile g (g^e) r) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,h⟩ := mem_tile.mp hy
  rw [←pow_add,←pow_succ'] at h
  have := positive_inj hd hz (by omega) (by omega) (by omega) (by omega) h
  omega

end Turn.DoubleArc

end Directions
