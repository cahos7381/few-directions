/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassPolynomial
public import Lehmer31.Weights.MassDecay

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! One flip pairs each binary word with its neighbour along a specified coordinate. -/

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def flip (i : Fin n) (b : Bits n) : Bits n := fun j => if j=i then !b j else b j

theorem flip_flip (i : Fin n) (b : Bits n) : flip i (flip i b) = b := by
  funext j
  by_cases h : j=i <;> simp [flip,h]

def swapDigit (i : Fin n) : Equiv.Perm (Bits n) :=
  ⟨flip i,flip i,flip_flip i,flip_flip i⟩

def binarySum {V : Type} [AddCommMonoid V] (a : Fin n → V) (b : Bits n) : V :=
  ∑ j, if b j then a j else 0

theorem flip_sum {V : Type} [AddCommMonoid V] (a : Fin n → V) (i : Fin n)
    (b : Bits n) (hb : b i = false) :
    binarySum a (flip i b) = binarySum a b + a i := by
  unfold binarySum
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => if b j then a j else 0)
    (mem_univ i)]
  simp only [flip,ite_true,hb,Bool.not_false, Bool.false_eq_true,ite_false,add_zero]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  simp [ne_of_mem_erase hj]

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)

theorem sum_step {i : Fin n} (f : Bits n → V)
    (hf : ∀ b, b i=false → f (flip i b) = f b + D.w) (hm : 1<m) :
    (∑ b, D.weight (D.T (f b))) ≤ rate m * (∑ b, D.weight (f b)) := by
  let g := fun b => D.weight (D.T (f b))
  let h := fun b => D.weight (f b)
  have step (b : Bits n) : g b + g (swapDigit i b) ≤ rate m * (h b + h (swapDigit i b)) := by
    change g b + g (flip i b) ≤ rate m * (h b + h (flip i b))
    dsimp only [g,h]
    cases hb : b i with
    | false => rw [hf b hb]; exact D.pair hm _
    | true =>
      have hv := hf (flip i b) (by simp [flip,hb])
      rw [flip_flip] at hv
      rw [hv,add_comm,add_comm (D.weight (f (flip i b)+D.w))]
      exact D.pair hm _
  have hall := sum_le_sum (s:=univ) fun b _ => step b
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,Equiv.sum_comp (swapDigit i) g,
    Equiv.sum_comp (swapDigit i) h] at hall
  change (∑ b, g b) ≤ rate m * (∑ b, h b)
  linarith

end Expansion

end MeasureGrowth

end Directions.Critical
