module

public import Directions.Conic.SpinWrap

/-!
# Equality at each adjacent pair for a set with as many directions as points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}

theorem exact_pair (hP : Regular P) (hm : (lines P).card=P.card)
    (hi : i+1<P.card) : vacancies P i=2 := by
  let m := P.card-1
  have hn : P.card=m+1 := by unfold m;omega
  have he := outer_pair hP (hm.trans hn) (by omega) (by omega)
  have hs := holes_count hP (k:=0) (by rw [slope_count hP,hm,Nat.add_zero])
  simp only [Nat.add_zero,Nat.zero_add,mul_one] at hs
  have h₀ : (∑ j∈range (m+1), (holes P j).card)=P.card := hn ▸ hs
  have h₁ := h₀
  rw [sum_range_succ] at h₀
  rw [sum_range_succ'] at h₁
  have hh : (∑ j∈range m, vacancies P j) ≤ 2*m := by
    unfold vacancies
    rw [sum_add_distrib]
    omega
  have hl := vacancies_lower hP (by omega)
  by_contra hx
  have ht : (∑ _∈range m, (2 : ℕ)) < ∑ j∈range m, vacancies P j :=
    sum_lt_sum (fun j _ => hl j) ⟨i,mem_range.mpr (by omega),lt_of_le_of_ne (hl i) (Ne.symm hx)⟩
  rw [sum_const,smul_eq_mul,card_range,mul_comm] at ht
  exact hh.not_gt ht

end Turn

end Directions
