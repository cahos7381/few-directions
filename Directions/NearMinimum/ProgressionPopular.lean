module

public import Directions.NearMinimum.ProgressionRemoval

/-!
# From large additive energy to a dense graph of popular sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Progressions

open Dilations
open scoped Classical Pointwise

variable {P X Y D U A S B : Finset ℂ} {x y z w p q u v t : ℂ}
    {n r k c m L N K M T H W R C F G : ℕ} {i j : ℂ × ℂ}

def plus (i : ℂ × ℂ) := i.1+i.2
def minus (i : ℂ × ℂ) := i.1-i.2

def popular (P : Finset ℂ) (K : ℕ) :=
  (P+P).filter fun t => P.card ≤ K*freq (P ×ˢ P) plus t

def nbr (P S : Finset ℂ) (x : ℂ) := P.filter fun y => x+y ∈ S

theorem count {E : Finset (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (h : ∀ u ∈ S, N ≤ K*freq E f u) :
    S.card*N ≤ K*E.card := by
  have h₁ : (∑ u ∈ S, freq E f u) ≤ E.card := by
    have h₂ := freq_sum (D:=E) (g:=f) (C:=S ∪ E.image f)
      (fun _ he => mem_union_right _ (mem_image_of_mem _ he))
    exact (sum_le_sum_of_subset subset_union_left).trans_eq h₂
  apply le_trans _ (Nat.mul_le_mul_left K h₁)
  rw [mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum h

theorem popular_bound (hn : 0<P.card) (K : ℕ) : (popular P K).card ≤ K*P.card := by
  have h := count (S:=popular P K) (E:=P ×ˢ P) (f:=plus) (N:=P.card) (K:=K)
    (fun _ hx => (mem_filter.mp hx).2)
  rw [card_product,←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hn

theorem plus_bound (P : Finset ℂ) (z : ℂ) : freq (P ×ˢ P) plus z ≤ P.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro i hi; exact (mem_product.mp (mem_filter.mp hi).1).1
  intro i hi j hj he
  have ht : i.1+i.2=j.1+j.2 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact Prod.ext he (add_left_cancel ((congrArg (·+i.2) he.symm).trans ht))

theorem popular_mass (hn : 0<P.card) (he : P.card^3 ≤ C*additive P) :
    P.card^2 ≤ (2*C)*∑ x ∈ P, (nbr P (popular P (2*C)) x).card := by
  let D := P ×ˢ P
  let S := popular P (2*C)
  have h₁ (i) (hi : i ∈ D) : 2*C*freq D plus (plus i) ≤
      P.card+2*C*P.card*(if plus i ∈ S then 1 else 0) := by
    split
    · simpa using (Nat.mul_le_mul_left (2*C) (plus_bound P (plus i))).trans
        (Nat.le_add_left (2*C*P.card) P.card)
    next h =>
      have hu := add_mem_add (mem_product.mp hi).1 (mem_product.mp hi).2
      exact (le_of_not_ge (fun hh => h (mem_filter.mpr ⟨hu,hh⟩))).trans (Nat.le_add_right ..)
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,←mul_sum,←mul_sum,←energy_sum,sum_const,smul_eq_mul] at h₂
  have h₃ : (∑ i ∈ D, if plus i ∈ S then 1 else 0 : ℕ) = ∑ x ∈ P, (nbr P S x).card := by
    rw [sum_product]
    exact sum_congr rfl (fun _ _ => (card_as_sum _ _).symm)
  rw [h₃,card_product] at h₂
  change P.card^2 ≤ 2*C*∑ x ∈ P, (nbr P S x).card
  change P.card^3 ≤ C*energy D plus at he
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [he,h₂]

end Progressions

end Directions
