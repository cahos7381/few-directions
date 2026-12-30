/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichIncidence

/-!
# A dense neighborhood with many common quotients
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {N K L M C B n r t s : ℕ}

open Dilations

namespace Quotients

variable {G : Type*} [Group G] {X Y D S U A F H : Finset G} {x y z u v : G} {i : G × G}

omit [Group G] in
theorem count {E : Finset (G × G)} {f : G × G → G}
    (h : ∀ u ∈ S, N ≤ K*freq E f u) :
    S.card*N ≤ K*E.card := by
  have h₁ : (∑ u ∈ S, freq E f u) ≤ E.card := by
    have h₂ := freq_sum (D:=E) (g:=f) (C:=S ∪ E.image f)
      (fun _ he => mem_union_right _ (mem_image_of_mem _ he))
    exact (sum_le_sum_of_subset subset_union_left).trans_eq h₂
  apply le_trans _ (Nat.mul_le_mul_left K h₁)
  rw [mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum h

def quotient (i : G × G) := i.1/i.2

def nbr (X S : Finset G) (x : G) := X.filter fun y => y/x ∈ S

def rich (S : Finset G) (N K : ℕ) :=
  (S/S).filter fun t => N ≤ K*freq (S ×ˢ S) quotient t

theorem rich_bound (S : Finset G) (N K : ℕ) : (rich S N K).card*N ≤ K*S.card^2 := by
  have h := count (S:=rich S N K) (E:=S ×ˢ S) (f:=quotient) (N:=N) (K:=K)
    (fun _ he => (mem_filter.mp he).2)
  simpa only [sq,card_product] using h

def common (X S : Finset G) (i : G × G) := X.filter fun z => i.1 ∈ nbr X S z ∧ i.2 ∈ nbr X S z

theorem popular_difference (hn : 0<X.card)
    (h : X.card ≤ K*(common X S i).card) : i.1/i.2 ∈ rich S X.card K := by
  have h₁ (z) (hz : z ∈ common X S i) :
      (i.1/z,i.2/z) ∈ S ×ˢ S ∧ quotient (i.1/z,i.2/z)=i.1/i.2 :=
    ⟨mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp hz).2.1).2,
      (mem_filter.mp (mem_filter.mp hz).2.2).2⟩,div_div_div_cancel_right ..⟩
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le h))
  obtain ⟨he,he'⟩ := h₁ _ hz
  refine mem_filter.mpr ⟨he' ▸ div_mem_div (mem_product.mp he).1 (mem_product.mp he).2,
    h.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun z => (i.1/z,i.2/z))
  · exact fun _ hu => mem_filter.mpr (h₁ _ hu)
  exact fun _ _ _ _ he => div_right_inj.mp (Prod.mk.inj he).1

def bad (X D : Finset G) := (X ×ˢ X).filter fun i => i.1/i.2 ∉ D

theorem bad_sum (X S D : Finset G) :
    (∑ z ∈ X, (bad (nbr X S z) D).card) = ∑ i ∈ bad X D, (common X S i).card := by
  have h₁ (z) : bad (nbr X S z) D =
      (bad X D).filter fun i => i.1 ∈ nbr X S z ∧ i.2 ∈ nbr X S z := by
    ext i
    simp only [bad,mem_filter,mem_product,nbr]
    tauto
  simp only [h₁,common,card_as_sum]
  rw [sum_comm]

theorem rare_sum (S : Finset G) (hn : 0<X.card) (K : ℕ) :
    K * ∑ z ∈ X, (bad (nbr X S z) (rich S X.card K)).card ≤ X.card^3 := by
  rw [bad_sum,mul_sum]
  have hc := card_filter_le (X ×ˢ X) fun i => i.1/i.2 ∉ rich S X.card K
  rw [card_product] at hc
  apply le_trans (b := (bad X (rich S X.card K)).card*X.card)
  · rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum (fun i hi => le_of_not_ge (fun h =>
      (mem_filter.mp hi).2 (popular_difference hn h)))
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

theorem second (hn : 0<X.card)
    (he : X.card^2 ≤ K*∑ x ∈ X, (nbr X S x).card) :
    X.card^3 ≤ K^2*∑ x ∈ X, (nbr X S x).card^2 := by
  have h := sum_mul_sq_le_sq_mul_sq X (fun _ => 1) (fun x => (nbr X S x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [Nat.pow_le_pow_left he 2,Nat.mul_le_mul_left (K^2) h]

theorem sample (hn : 0<X.card) (he : X.card^2 ≤ K*∑ x ∈ X, (nbr X S x).card)
    (ht : S.card ≤ K*X.card) :
    ∃ Y ⊆ X, X.card ≤ 2*K*Y.card ∧
      ∃ D : Finset G, D.card ≤ 16*K^4*X.card ∧ 8*(bad Y D).card ≤ Y.card^2 := by
  let D := rich S X.card (16*K^2)
  have hk : 0<K := Nat.pos_of_mul_pos_right ((pow_pos hn 2).trans_le he)
  have hs : D.card ≤ 16*K^4*X.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (rich_bound ..).trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)
  have h : (∑ z ∈ X, (X.card^2+16*K^2*(bad (nbr X S z) D).card)) ≤
      ∑ z ∈ X, 2*K^2*(nbr X S z).card^2 := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←mul_sum]
    unfold D
    linarith only [second hn he,rare_sum S hn (16*K^2)]
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le (card_pos.mp hn) h
  let Y := nbr X S z
  change X.card^2+16*K^2*(bad Y D).card ≤ 2*K^2*Y.card^2 at hz
  refine ⟨Y,filter_subset ..,?_,D,hs,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hz,Nat.zero_le (K^2*(bad Y D).card),Nat.zero_le (K^2*Y.card^2)]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*K^2 by positivity)
  linarith only [hz,Nat.zero_le (X.card^2)]

end Quotients

end Directions.BandGap.Lift.Rich
