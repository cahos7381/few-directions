module

public import Directions.Occupancy.Buckets

/-!
# A common-neighbour count with explicit constants

There are 2k neighbourhoods in a universe of size Dk, with at least k²
incidences. If k ≥ 8D then two different neighbourhoods share at least
k/(8D) elements. This is the only averaging result used to find a conic.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Incidence

variable {α β : Type*} [DecidableEq β]

theorem count_both (I : Finset α) (U : Finset β) (N : α → Finset β)
    (hs : ∀ i ∈ I, N i ⊆ U) :
    (∑ i ∈ I, (N i).card) = ∑ y ∈ U, (I.filter (fun i => y ∈ N i)).card := by
  calc
    _ = ∑ i ∈ I, ∑ y ∈ U, if y ∈ N i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      have he : U.filter (fun y => y ∈ N i) = N i := by
        ext y
        rw [mem_filter, and_iff_right_of_imp (fun h => hs i hi h)]
      rw [sum_boole, he, Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

theorem count_pairs (I : Finset α) (U : Finset β) (N : α → Finset β)
    (hs : ∀ i ∈ I, N i ⊆ U) :
    (∑ y ∈ U, (I.filter (fun i => y ∈ N i)).card ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card := by
  let B (p : α × α) := N p.1 ∩ N p.2
  have hsub : ∀ p ∈ I ×ˢ I, B p ⊆ U := fun _ hp =>
    inter_subset_left.trans (hs _ (mem_product.mp hp).1)
  have he (y : β) : (I ×ˢ I).filter (fun p => y ∈ B p) =
      (I.filter (fun i => y ∈ N i)) ×ˢ (I.filter (fun i => y ∈ N i)) := by
    ext
    simp only [B, mem_filter, mem_product, mem_inter]
    tauto
  have h := count_both _ _ _ hsub
  rw [sum_product] at h
  simp only [he, card_product, ← pow_two] at h
  exact h.symm

theorem cauchy (I : Finset α) (U : Finset β) (N : α → Finset β)
    (hs : ∀ i ∈ I, N i ⊆ U) :
    (∑ i ∈ I, (N i).card) ^ 2 ≤
      U.card * ∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card := by
  rw [count_both I U N hs, ← count_pairs I U N hs]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (fun y => (I.filter (fun i => y ∈ N i)).card)

theorem shared {k D : ℕ} {I : Finset α} {U : Finset β} {N : α → Finset β}
    (hk : 0 < k) (hD : 8 * D ≤ k) (hI : I.card = 2 * k) (hU : U.card ≤ D * k)
    (hs : ∀ i ∈ I, N i ⊆ U) (hn : ∀ i ∈ I, (N i).card ≤ k)
    (hcount : k * k ≤ ∑ i ∈ I, (N i).card) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ k ≤ 8 * D * (N i ∩ N j).card := by
  classical
  by_contra! hbad
  have hdiag : ∀ i ∈ I, 8 * D * (∑ j ∈ I, (N i ∩ N j).card) ≤ 3 * k ^ 2 := by
    intro i hi
    rw [mul_sum, ← sum_erase_add _ _ hi]
    have hoff : (∑ j ∈ I.erase i, 8 * D * (N i ∩ N j).card) ≤ (I.erase i).card * k := by
      rw [← smul_eq_mul (I.erase i).card k, ← sum_const]
      apply sum_le_sum
      intro j hj
      exact (hbad i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm).le
    rw [inter_self]
    calc
      _ ≤ (I.erase i).card * k + 8 * D * (N i).card := Nat.add_le_add_right hoff _
      _ ≤ (2 * k) * k + k * k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (card_erase_le.trans_eq hI))
          (Nat.mul_le_mul hD (hn i hi))
      _ = _ := by ring
  have hall : 8 * D * (∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card) ≤ 6 * k ^ 3 := by
    rw [mul_sum]
    refine (sum_le_sum hdiag).trans_eq ?_
    rw [sum_const, smul_eq_mul, hI]
    ring
  have hlow := (Nat.pow_le_pow_left hcount 2).trans
    ((cauchy _ _ _ hs).trans (Nat.mul_le_mul_right _ hU))
  have hf : 8 * k ^ 4 ≤ 6 * k ^ 4 := by
    calc
      _ = 8 * (k * k) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 hlow
      _ = k * (8 * D * (∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card)) := by ring
      _ ≤ k * (6 * k ^ 3) := Nat.mul_le_mul_left _ hall
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hf (by positivity)
  omega

end Incidence
end Directions
