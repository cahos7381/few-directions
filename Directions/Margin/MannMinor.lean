module

public import Directions.Margin.MannMatch
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A maximal minor away from one distinguished column
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

open Matrix
variable {F : ι → α → ℂ} {R : Fin n → ι} {J : Fin n → α} {d e : α} {i : ι}

def head {β : Type*} (x : β) (X : Fin n → β) : Fin (n+1) → β :=
  Fin.cons (α:=fun _ => β) x X

theorem head_zero {β : Type*} (x : β) (X : Fin n → β) : head x X 0 = x := rfl
theorem head_succ {β : Type*} (x : β) (X : Fin n → β) (j : Fin n) :
    head x X j.succ = X j := by simp [head]

def frame (F : ι → α → ℂ) (R : Fin n → ι) (J : Fin n → α) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => F (R b) (J a)

def minor (F : ι → α → ℂ) (S : Finset ι) (d : α) (n : ℕ) : Prop :=
  ∃ (R : Fin n → ι) (J : Fin n → α),
    (∀ j, R j∈S) ∧ (∀ j, J j≠d) ∧ (frame F R J).det ≠ 0

theorem head_mem (hi : i ∈ S) (hr : ∀ j, R j∈S) (j) : head i R j ∈ S := by
  cases j using Fin.cases with
  | zero => exact hi
  | succ j => rw [head_succ]; exact hr j

theorem head_avoid (he : e ≠ d) (hj : ∀ j, J j≠d) (j) : head e J j ≠ d := by
  cases j using Fin.cases with
  | zero => exact he
  | succ j => rw [head_succ]; exact hj j

theorem injective (hd : (frame F R J).det ≠ 0) : Function.Injective J := by
  intro i j he
  by_contra hn
  apply hd
  apply det_zero_of_row_eq hn
  ext x
  simp only [frame,of_apply,he]

theorem size [Fintype α] (hm : minor F S d n) : n+1 ≤ Fintype.card α := by
  obtain ⟨R,J,-,hj,hd⟩ := hm
  have hi : Function.Injective (head d J) := by
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [head_zero,head_succ] at he
    · rfl
    · exact False.elim (hj _ he.symm)
    · exact False.elim (hj _ he)
    exact congrArg Fin.succ (injective hd he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem largest [Fintype α] (F : ι → α → ℂ) (S : Finset ι) (d : α) :
    ∃ n, minor F S d n ∧ ¬minor F S d (n+1) := by
  let r := Nat.findGreatest (minor F S d) (Fintype.card α)
  have hz : minor F S d 0 := by
    exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,by rw [det_isEmpty]; exact one_ne_zero⟩
  refine ⟨r,Nat.findGreatest_spec (Nat.zero_le _) hz,fun he => ?_⟩
  have h : r+1 ≤ r := Nat.le_findGreatest (Nat.le_of_succ_le (size he)) he
  omega

end Mann

end Directions
