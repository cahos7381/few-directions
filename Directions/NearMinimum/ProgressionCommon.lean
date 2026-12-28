module

public import Directions.NearMinimum.ProgressionPopular

/-!
# Common neighbors force frequently represented differences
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

def rich (S : Finset ℂ) (N K : ℕ) :=
  (S-S).filter fun t => N ≤ K*freq (S ×ˢ S) minus t

theorem rich_bound (S : Finset ℂ) (N K : ℕ) : (rich S N K).card*N ≤ K*S.card^2 := by
  have h := count (S:=rich S N K) (E:=S ×ˢ S) (f:=minus) (N:=N) (K:=K)
    (fun _ he => (mem_filter.mp he).2)
  simpa only [sq,card_product] using h

def common (P S : Finset ℂ) (i : ℂ × ℂ) := P.filter fun z => i.1 ∈ nbr P S z ∧ i.2 ∈ nbr P S z

theorem popular_difference (hn : 0<P.card)
    (h : P.card ≤ K*(common P S i).card) : i.1-i.2 ∈ rich S P.card K := by
  have h₁ (z) (hz : z ∈ common P S i) :
      (z+i.1,z+i.2) ∈ S ×ˢ S ∧ minus (z+i.1,z+i.2)=i.1-i.2 :=
    ⟨mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp hz).2.1).2,
      (mem_filter.mp (mem_filter.mp hz).2.2).2⟩,add_sub_add_left_eq_sub ..⟩
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le h))
  obtain ⟨he,he'⟩ := h₁ _ hz
  refine mem_filter.mpr ⟨he' ▸ sub_mem_sub (mem_product.mp he).1 (mem_product.mp he).2,
    h.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun z => (z+i.1,z+i.2))
  · exact fun _ hu => mem_filter.mpr (h₁ _ hu)
  exact fun _ _ _ _ he => add_right_cancel (Prod.mk.inj he).1

def bad (X D : Finset ℂ) := (X ×ˢ X).filter fun i => i.1-i.2 ∉ D

theorem bad_sum (P S D : Finset ℂ) :
    (∑ z ∈ P, (bad (nbr P S z) D).card) = ∑ i ∈ bad P D, (common P S i).card := by
  have h₁ (z) : bad (nbr P S z) D =
      (bad P D).filter fun i => i.1 ∈ nbr P S z ∧ i.2 ∈ nbr P S z := by
    ext i
    simp only [bad,mem_filter,mem_product,nbr]
    tauto
  simp only [h₁,common,card_as_sum]
  rw [sum_comm]

theorem rare_sum (S : Finset ℂ) (hn : 0<P.card) (K : ℕ) :
    K * ∑ z ∈ P, (bad (nbr P S z) (rich S P.card K)).card ≤ P.card^3 := by
  rw [bad_sum,mul_sum]
  have hc := card_filter_le (P ×ˢ P) fun i => i.1-i.2 ∉ rich S P.card K
  rw [card_product] at hc
  apply le_trans (b := (bad P (rich S P.card K)).card*P.card)
  · rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum (fun i hi => le_of_not_ge (fun h =>
      (mem_filter.mp hi).2 (popular_difference hn h)))
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

end Progressions

end Directions
