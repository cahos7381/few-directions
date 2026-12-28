module

public import Directions.NearMinimum.ProgressionCommon

/-!
# A dense set whose differences mostly lie in a small set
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

theorem second (hn : 0<P.card)
    (he : P.card^2 ≤ K*∑ x ∈ P, (nbr P S x).card) :
    P.card^3 ≤ K^2*∑ x ∈ P, (nbr P S x).card^2 := by
  have h := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun x => (nbr P S x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [Nat.pow_le_pow_left he 2,Nat.mul_le_mul_left (K^2) h]

theorem sample (hn : 0<P.card) (he : P.card^2 ≤ K*∑ x ∈ P, (nbr P S x).card)
    (ht : S.card ≤ K*P.card) :
    ∃ X ⊆ P, P.card ≤ 2*K*X.card ∧
      ∃ D : Finset ℂ, D.card ≤ 16*K^4*P.card ∧ 8*(bad X D).card ≤ X.card^2 := by
  let D := rich S P.card (16*K^2)
  have hk : 0<K := Nat.pos_of_mul_pos_right ((pow_pos hn 2).trans_le he)
  have hs : D.card ≤ 16*K^4*P.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (rich_bound ..).trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)
  have h : (∑ z ∈ P, (P.card^2+16*K^2*(bad (nbr P S z) D).card)) ≤
      ∑ z ∈ P, 2*K^2*(nbr P S z).card^2 := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←mul_sum]
    unfold D
    linarith only [second hn he,rare_sum S hn (16*K^2)]
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le (card_pos.mp hn) h
  let X := nbr P S z
  change P.card^2+16*K^2*(bad X D).card ≤ 2*K^2*X.card^2 at hz
  refine ⟨X,filter_subset ..,?_,D,hs,?_⟩
  · apply Views.Tenth.monotone_pow (by decide : 2 ≠ 0)
    linarith only [hz,Nat.zero_le (K^2*(bad X D).card),Nat.zero_le (K^2*X.card^2)]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*K^2 by positivity)
  linarith only [hz,Nat.zero_le (P.card^2)]

end Progressions

end Directions
