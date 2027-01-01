/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGInactive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Integer words and their action on boundaries. -/

namespace ComplexGap

namespace Algebraic

/-- A sum of at most `m` signed letters. -/
inductive Word (P : Finset ℂ) : ℂ → ℕ → Prop where
  | atom {x : ℂ} : x ∈ P → Word P x 1
  | zero : Word P 0 0
  | add {x y : ℂ} {m n : ℕ} : Word P x m → Word P y n → Word P (x+y) (m+n)
  | neg {x : ℂ} {m : ℕ} : Word P x m → Word P (-x) m
  | weaken {x : ℂ} {m n : ℕ} : Word P x m → m ≤ n → Word P x n

namespace Word

variable {P : Finset ℂ} {x q : ℂ} {m c : ℕ}

theorem shift {A : Finset ℂ} {e : ℕ} (h : Word P x m) (ha : Moves A e P) :
    Step A (m*e) x := by
  induction h with
  | atom hx => rw [one_mul];exact ha _ hx
  | zero => rw [zero_mul];exact Step.zero _
  | add _ _ ih jl => rw [add_mul];exact ih.add jl
  | neg _ ih => exact ih.neg
  | weaken _ hl ih => exact ih.mono (Nat.mul_le_mul_right _ hl)

theorem mul_left (h : Word P x m) (hq : ∀ y∈P, Word P (q*y) c) :
    Word P (q*x) (m*c) := by
  induction h with
  | atom hx => rw [one_mul];exact hq _ hx
  | zero => rw [zero_mul,mul_zero];exact zero
  | add _ _ ih jl => rw [add_mul,mul_add];exact ih.add jl
  | neg _ ih => rw [mul_neg];exact ih.neg
  | weaken _ hl ih => exact ih.weaken (Nat.mul_le_mul_right _ hl)

theorem exists_smul (h : Word P x m) (a : ℤ) : ∃ n, Word P (a • x) n := by
  induction a using Int.induction_on with
  | zero => rw [zero_smul];exact ⟨_,zero⟩
  | succ i ih =>
    obtain ⟨_,hi⟩ := ih
    rw [add_smul,one_smul]
    exact ⟨_,hi.add h⟩
  | pred i ih =>
    obtain ⟨_,hi⟩ := ih
    rw [sub_smul,one_smul,sub_eq_add_neg]
    exact ⟨_,hi.add h.neg⟩

theorem of_span_mul {B : Finset ℂ} (hx : x ∈ Submodule.span ℤ (↑B : Set ℂ))
    (h : ∀ b∈B, b*q ∈ P) : ∃ n, Word P (x*q) n := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨_,atom (h _ hy)⟩
  | zero => rw [zero_mul];exact ⟨_,zero⟩
  | add y z _ _ ih jl =>
    rw [add_mul]
    obtain ⟨_,hi⟩ := ih
    obtain ⟨_,hj⟩ := jl
    exact ⟨_,hi.add hj⟩
  | smul a y _ ih =>
    rw [smul_mul_assoc]
    obtain ⟨_,hi⟩ := ih
    exact hi.exists_smul a

theorem uniform {Y : Finset ℂ} (h : ∀ y∈Y, ∃ m, Word P y m) :
    ∃ c, 0 < c ∧ ∀ y∈Y, Word P y c := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert y Y _ ih =>
    obtain ⟨m,hm⟩ := h y (mem_insert_self _ _)
    obtain ⟨c,hc,hh⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    refine ⟨m+c,by omega,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hm.weaken (by omega)
    · exact (hh _ hz).weaken (by omega)

end Word

end Algebraic

end ComplexGap

end Directions.Critical
