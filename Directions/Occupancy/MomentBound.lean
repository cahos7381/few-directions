module

public import Directions.Occupancy.Energy

/-!
# Comparing upper and lower bounds on the same energy

All estimates are in natural numbers. No asymptotic or regularity input.
For |A| ≥ 1000 and |restricted A| ≤ 1.668 |A| there are no missing squares
when every group element has at most two square roots.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Energy

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}

/-- On all but the identity and a possible involution:
0.33 a ≤ r ≤ 0.84 a, so r² ≤ 1.17 a r - 0.2772 a². -/
theorem moment_pointwise (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A)
    (hn : 1000 ≤ A.card) (hl : 250 * (restricted A).card ≤ 417 * A.card)
    (d : G) (hd : d ∈ A / A) :
    10000 * r A d ^ 2 + 2772 * A.card ^ 2 ≤
      11700 * A.card * r A d + if d * d = 1 then 10000 * A.card ^ 2 else 0 := by
  split_ifs with he
  · have hu := r_le A d
    nlinarith [Nat.mul_le_mul_left (r A d) hu]
  · have hmin : 33 * A.card ≤ 100 * r A d := by
      have := r_lower hd
      omega
    have hmax : 100 * r A d ≤ 84 * A.card := by
      have := full_lower hsq h1 hm
      have := missing_card A
      have := r_upper A he
      omega
    nlinarith [Nat.mul_le_mul hmin hmax]

theorem moment_upper (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A)
    (hn : 1000 ≤ A.card) (hl : 250 * (restricted A).card ≤ 417 * A.card) :
    10000 * energy A ≤ 6156 * A.card ^ 3 + 25544 * A.card ^ 2 := by
  have hb := sum_le_sum (moment_pointwise hsq h1 hm hn hl)
  have he : ((A / A).filter (fun d => d * d = 1)).card ≤ 2 :=
    hsq _ 1 (fun _ hx => (mem_filter.mp hx).2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_r, ← sum_filter] at hb
  have hd := quotient_size hsq h1 hm
  unfold energy
  nlinarith only [hb, Nat.mul_le_mul_right (2772 * A.card ^ 2) hd,
    Nat.mul_le_mul_right (10000 * A.card ^ 2) he]

theorem restricted_sum (A : Finset G) :
    A.card ^ 2 ≤ (∑ y ∈ restricted A, s A y) + A.card := by
  let N (x : G) := translate x (A.erase x)
  have hs (x : G) (hx : x ∈ A) : N x ⊆ restricted A := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_translate_iff.mp hy
    exact mul_mem_restricted hx (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm
  have hy (y : G) : A.filter (fun x => y ∈ N x) ⊆ A.filter (fun x => y ∈ translate x A) := by
    intro x hx
    obtain ⟨h, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h, translate_mono x (erase_subset ..) he⟩
  have hc : ∑ x ∈ A, ((N x).card + 1) = A.card ^ 2 := by
    rw [sq]
    apply sum_const_nat
    intro x hx
    unfold N
    rw [card_translate, card_erase_add_one hx]
  rw [← hc, sum_add_distrib, Incidence.count_both _ _ _ hs, sum_const, smul_eq_mul, mul_one]
  exact Nat.add_le_add_right (sum_le_sum (fun y _ => card_le_card (hy y))) _

/-- Tangents to the square function at a/2 on A and at 3a/4 elsewhere. -/
theorem tangent_lower (A : Finset G) (x : G) :
    24 * A.card * s A x + (if x ∈ A then 5 * A.card ^ 2 else 0) ≤
    (16 * (s A x) ^ 2 + 9 * A.card ^ 2) + (if x ∈ A then 8 * A.card * s A x else 0) := by
  split_ifs
  · nlinarith [sq_nonneg ((A.card : ℤ) - 2 * s A x)]
  · nlinarith [sq_nonneg (3 * (A.card : ℤ) - 4 * s A x)]

theorem moment_lower (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A) :
    25 * A.card ^ 3 ≤ 16 * energy A + 9 * (restricted A).card * A.card ^ 2 + 37 * A.card ^ 2 := by
  let R := restricted A
  let B := R.filter fun x => x ∈ A
  have hs : B ⊆ A := fun x hx => (mem_filter.mp hx).2
  have hb : A.card ≤ B.card + 1 := by
    have hsub : A.erase 1 ⊆ B := by
      intro x hx
      obtain ⟨hne, ha⟩ := mem_erase.mp hx
      exact mem_filter.mpr ⟨by simpa using mul_mem_restricted ha h1 hne, ha⟩
    have := card_le_card hsub
    rw [card_erase_of_mem h1] at this
    omega
  have ha : 2 * ∑ x ∈ B, s A x ≤ A.card * (A.card + 2) :=
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hs)).trans (partial_sum hsq hm)
  have he : ∑ x ∈ R, (s A x) ^ 2 ≤ energy A := by
    rw [energy_eq]
    exact sum_le_sum_of_subset (restricted_subset _)
  have ht := sum_le_sum (s := R) (fun x _ => tangent_lower A x)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul] at ht
  have hr := restricted_sum A
  unfold B R at *
  nlinarith only [ht, Nat.mul_le_mul_right (5 * A.card ^ 2) hb,
    Nat.mul_le_mul_left (4 * A.card) ha, Nat.mul_le_mul_left 16 he, Nat.mul_le_mul_left (24 * A.card) hr]

theorem incompatible (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A)
    (hn : 1000 ≤ A.card) (hl : 250 * (restricted A).card ≤ 417 * A.card) : False := by
  have hu := moment_upper hsq h1 hm hn hl
  have hd := moment_lower hsq h1 hm
  have h0 : 0 < A.card := by omega
  nlinarith only [hu, hd, Nat.mul_le_mul_right (A.card ^ 2) hl,
    Nat.mul_le_mul_right (A.card ^ 2) hn, show 0 < A.card ^ 2 by positivity]

end Energy

/-- A purely finite substitute for triangle removal in the small-product theorem. -/
theorem no_missing {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}
    (hsq : SquareBound G) (hn : 1000 ≤ A.card)
    (hl : 250 * (restricted A).card ≤ 417 * A.card) : restricted A = A * A := by
  apply Subset.antisymm (restricted_subset _)
  intro z hz
  by_contra hm
  obtain ⟨B, hc, hr, h1, hM⟩ := Energy.normalize
    (show (missing A).Nonempty from ⟨z, mem_sdiff.mpr ⟨hz, hm⟩⟩)
  exact Energy.incompatible hsq h1 hM (by omega) (by omega)

end Directions
