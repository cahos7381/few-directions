module

public import Directions.Occupancy.Basic

/-!
# Exact integer weights for a random vertex sample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

variable {α β γ δ : Type} [DecidableEq α] {P S : Finset α} {k b : ℕ}

def keep (A : Finset β) (f : β → Finset α) (X : Finset α) :=
  A.filter fun i => Disjoint X (f i)

theorem weight (hk : 0 < k) (hs : S ⊆ P) :
    k^S.card * (∑ X ∈ P.powerset with Disjoint X S, (k-1)^X.card) = k^P.card := by
  have h : P.powerset.filter (fun X => Disjoint X S) = (P \ S).powerset := by
    ext X
    simp only [mem_filter,mem_powerset,subset_sdiff]
  rw [h]
  have h' := prod_add_one (f := fun _ => k-1) (P \ S)
  simp only [show k - 1 + 1 = k by omega,prod_const] at h'
  rw [← h',← pow_add,add_comm,card_sdiff_add_card_eq_card hs]

theorem sample (hk : 0 < k) (A : Finset β) (f : β → Finset α)
    (hs : ∀ i ∈ A, f i ⊆ P) (hc : ∀ i ∈ A, (f i).card = b) :
    k^b * (∑ X ∈ P.powerset, (k-1)^X.card * (keep A f X).card) = k^P.card * A.card := by
  have h (X : Finset α) : (k-1)^X.card * (keep A f X).card =
      ∑ i ∈ A, if Disjoint X (f i) then (k-1)^X.card else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  simp_rw [h]
  rw [sum_comm,mul_sum]
  apply Eq.trans (b := ∑ _ ∈ A, k^P.card)
  · apply sum_congr rfl
    intro i hi
    rw [←sum_filter,← hc i hi]
    exact weight hk (hs i hi)
  simp [mul_comm]

theorem crossing_mean (hk : 0 < k) (A : Finset β) (B : Finset γ) (C : Finset δ)
    (f : β → Finset α) (g : γ → Finset α) (h : δ → Finset α)
    (ha : ∀ i ∈ A, f i ⊆ P ∧ (f i).card = 2)
    (hb : ∀ i ∈ B, g i ⊆ P ∧ (g i).card = 1)
    (hc : ∀ i ∈ C, h i ⊆ P ∧ (h i).card = 4)
    (hw : ∀ X ∈ P.powerset, (keep A f X).card ≤ 3*(keep B g X).card + (keep C h X).card) :
    k^2 * A.card ≤ 3*k^3*B.card + C.card := by
  have h₁ := sample hk A f (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2)
  have h₂ := sample hk B g (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2)
  have h₃ := sample hk C h (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2)
  have ht := sum_le_sum (s := P.powerset) fun X hx => Nat.mul_le_mul_left ((k-1)^X.card) (hw X hx)
  simp only [mul_add,mul_left_comm _ (3:ℕ),sum_add_distrib,←mul_sum] at ht
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < k^P.card)
  calc
    _ = k^2 * (k^P.card * A.card) := by ring
    _ = k^4 * (∑ X ∈ P.powerset, (k-1)^X.card * (keep A f X).card) := by rw [← h₁]; ring
    _ ≤ _ := Nat.mul_le_mul_left (k^4) ht
    _ = 3*k^3*(k^P.card*B.card) + k^P.card*C.card := by rw [←h₂,←h₃]; ring
    _ = _ := by ring

end ST

end Directions
