module

public import Lift30.Background.Structure.BorderOrderBijection

/-!
# The exceptional congruence class two modulo four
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


theorem shift_exists (hq : 3≤q) (hN : 4*q-2<N) :
    (shiftKeys q N).Nonempty ↔ Even N := by
  constructor
  · rintro ⟨i,hi⟩
    exact (shift_key.mp hi).1
  exact fun he => ⟨1,shift_key.mpr ⟨he,by decide,by omega,Nat.coprime_one_left _,by omega⟩⟩

theorem near_top (h : N%4=2) (ha : i∈holeKeys q N) : 4*(2*q+1)<N := by
  obtain ⟨hi,hl,hc,ht⟩ := hole_key.mp ha
  have hd : 2∣N := by omega
  have he := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right hd hc)
  obtain ⟨u,hu⟩ := he
  have hh : 4≤N-2*i := by omega
  rw [mul_comm 4]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh) ht

theorem top_odd (hq : 3≤q) (hN : 4*q<N) (h : N%2=1) :
    N/2∈holeKeys q N := by
  have ht : N-2*(N/2)=1 := by omega
  refine hole_key.mpr ⟨by omega,by omega,?_,by rw [ht];omega⟩
  have hc := (Nat.coprime_add_mul_right_right (N/2) 1 2).mpr (Nat.coprime_one_right _)
  rwa [show 1+2*(N/2)=N by omega] at hc

theorem top_four (hq : 3≤q) (hN : 4*q<N) (h : N%4=0) :
    N/2-1∈holeKeys q N := by
  have ht : N-2*(N/2-1)=2 := by omega
  refine hole_key.mpr ⟨by omega,by omega,?_,by rw [ht];omega⟩
  have ho : Odd (N/2-1) := Nat.odd_iff.mpr (by omega)
  have hc := (Nat.coprime_add_mul_right_right (N/2-1) 2 2).mpr (Nat.coprime_two_right.mpr ho)
  rwa [show 2+2*(N/2-1)=N by omega] at hc

theorem top_two (hN : 4*(2*q+1)<N) (h : N%4=2) :
    N/2-2∈holeKeys q N := by
  have ht : N-2*(N/2-2)=4 := by omega
  refine hole_key.mpr ⟨by omega,by omega,?_,by rw [ht];omega⟩
  have ho : Odd (N/2-2) := Nat.odd_iff.mpr (by omega)
  have hc := Nat.coprime_two_right.mpr ho
  have hh := (Nat.coprime_add_mul_right_right (N/2-2) 4 2).mpr (hc.mul_right hc)
  rwa [show 4+2*(N/2-2)=N by omega] at hh

theorem hole_exists (hq : 3≤q) (hN : 4*q<N) :
    (holeKeys q N).Nonempty ↔ N%4≠2 ∨ 4*(2*q+1)<N := by
  constructor
  · rintro ⟨i,hi⟩
    exact or_iff_not_imp_left.mpr (fun h => near_top (not_not.mp h) hi)
  intro h
  by_cases ho : N%2=1
  · exact ⟨_,top_odd hq hN ho⟩
  by_cases hf : N%4=0
  · exact ⟨_,top_four hq hN hf⟩
  exact ⟨_,top_two (h.resolve_left (by omega)) (by omega)⟩

end Turn.Margin

end Directions
