module

public import Addenda.Angles.AngleRayCost

/-!
# Small integral vectors preserving one selected strict comparison
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {p : Fin (n+1) → ℤ} {a b : Fin (n+1) → ℝ}

theorem prepare (hp : 0<up p ⬝ᵥ a) :
    satisfies (insert p (activeRows (rows n) a)) up (fun i => (fee p i:ℝ))
      ((up p ⬝ᵥ a)⁻¹ • a) := by
  intro i hi
  dsimp only
  rw [dotProduct_smul,smul_eq_mul,fee]
  split_ifs with h
  · subst i
    rw [inv_mul_cancel₀ hp.ne',Int.cast_one]
  have he := (mem_filter.mp ((mem_insert.mp hi).resolve_left h)).2
  rw [Int.cast_zero]
  exact mul_nonneg (inv_nonneg.mpr hp.le) he

theorem weak (hp : 0<up p ⬝ᵥ a) :
    ∃ z : Fin (n+1) → ℤ, |z 0|≤(2:ℤ)^n ∧ 0<up p ⬝ᵥ up z ∧
      ∀ i∈rows n,0≤up i ⬝ᵥ a → 0≤up i ⬝ᵥ up z := by
  let C := insert p (activeRows (rows n) a)
  have hd : detects C up := by
    intro d hn
    obtain ⟨i,hi,hh⟩ := positive_axes a (rows n) axis_row (fun j => signed_row (axis_row j)) d hn
    exact ⟨i,mem_insert_of_mem hi,hh⟩
  obtain ⟨b,hb,g,hg,hg',he⟩ := vertex hd (prepare hp)
  let M := Matrix.of (fun i => g i)
  let f := fun i => fee p (g i)
  have hv : (extend M).det≠0 := hg'
  have hm : extend M *ᵥ b=up f := funext he
  obtain ⟨z,t,ht,hz,hc⟩ := positive_cramer hv hm
  have hh : satisfies C up (fun i => (fee p i:ℝ)) (up z) := by
    rw [hz]
    exact rescale hb (by intro i _;unfold fee;split_ifs <;> norm_num) ht
  refine ⟨z,(hc 0).trans_le (single_cost (p:=p) hv ?_),?_,?_⟩
  · intro i hi
    have h₀ := (mem_insert.mp (hg i)).resolve_left hi
    exact (mem_filter.mp (mem_filter.mp h₀).1).2
  · have hh' := hh p (mem_insert_self ..)
    simp only [fee,ite_true,Int.cast_one] at hh'
    exact zero_lt_one.trans_le hh'
  intro i hi hi'
  have hv := hh i (mem_insert_of_mem (mem_filter.mpr ⟨hi,hi'⟩))
  exact le_trans (by dsimp only [fee];split_ifs <;> norm_num) hv

end AngleRay

end Directions
