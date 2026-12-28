module

public import Directions.NearMinimum.HighEndpoint

/-!
# Simplifying all low counts on and beyond the two final rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

namespace Solo

theorem absent (hn : 42 ≤ n) (ha : n ≤ 2*k+3) : indices n k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  have he := (eligible_mem.mp ht)
  have hd := Twin.Short.defect_bound (order n t) (stride k t)
  have hsmall := he.2.1
  have heq := he.2.2.1
  unfold order stride at hd hsmall heq
  have : t.1 ≤ 3 := heq.le.trans hd
  unfold Twin.Short.defect at heq
  split_ifs at heq <;> simp only [Nat.even_iff] at * <;> omega

end Solo

def outerFour (n k : ℕ) := (Even n ∧ Even k) ∨ (Odd n ∧ (k%4 = 0 ∨ k%4 = 3))

instance (n k : ℕ) : Decidable (outerFour n k) := by unfold outerFour;infer_instance

def outerFourCard (n k : ℕ) : Cardinal :=
  if Even n then if Even k then 𝔠 else 0
  else if k%4 = 0 then ((n+1-k)/4 : ℕ) else if k%4 = 3 then ((k+1)/4 : ℕ) else 0

theorem outer_six (ha : n ≤ 2*k+3) (hk : k+6 ≤ n) :
    Twin.Allowed n k ↔ Even n ∧ 4 ∣ k := by
  unfold Twin.Allowed
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega,fun h => by omega⟩⟩

theorem outer_can (ha : n ≤ 2*k+3) (hk : k+6 ≤ n) :
    Twin.Can n k ↔ Odd n ∧ (k%4 = 0 ∨ k%4 = 3) := by
  simp only [Twin.Can,Twin.step,Nat.even_iff,Nat.odd_iff]
  omega

theorem outer_odd_count (ha : n ≤ 2*k+3) (hk : k+6 ≤ n) (ho : Odd n) :
    Twin.twinCount n k = if k%4 = 0 then (n+1-k)/4 else if k%4 = 3 then (k+1)/4 else 0 := by
  unfold Twin.twinCount Twin.puncturedCount
  split
  next h =>
    have := ((outer_can ha hk).mp h).2
    rw [Nat.odd_iff] at ho
    split_ifs <;> omega
  next h =>
    have he : ¬(k%4 = 0 ∨ k%4 = 3) := fun h' => h ((outer_can ha hk).mpr ⟨ho,h'⟩)
    split_ifs <;> omega

theorem outer_boundary (hn : 42 ≤ n) (ha : n ≤ 2*k+3) (hk : k+6 ≤ n) :
    boundaryTest n k ↔ outerFour n k := by
  rw [boundaryTest,outerFour,boundaryCount,Solo.absent hn ha,card_empty,zero_add]
  rcases Nat.even_or_odd n with he|he
  · rw [Twin.zero_even hn he,←Nat.not_even_iff_odd]
    simp [he]
  rw [outer_odd_count ha hk he]
  have h := Nat.not_even_iff_odd.mpr he
  simp only [he,h,false_and,false_or,true_and]
  split_ifs <;> omega

theorem outer_boundary_card (hn : 42 ≤ n) (ha : n ≤ 2*k+3) (hk : k+6 ≤ n) :
    boundaryCard n k = outerFourCard n k := by
  unfold boundaryCard outerFourCard boundaryCount
  rw [Solo.absent hn ha,card_empty,zero_add]
  rcases Nat.even_or_odd n with he|he
  · simp [he,Twin.zero_even hn he]
  rw [outer_odd_count ha hk he]
  simp only [Nat.not_even_iff_odd.mpr he,false_and,ite_false]
  split_ifs <;> simp


def outerFloor (n k : ℕ) :=
  if Even n ∧ 4 ∣ k then 2*n-6
  else if outerFour n k then 2*n-4
  else if 2*k+3 ≤ n then 2*n-3 else 2*n-2

theorem outer_lower (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (hs : n ≤ 2*k+3) (h : Attains n k m) : outerFloor n k ≤ m := by
  have hk := Hidden.hull_six hc hn ha
  have hl := (sevenThreshold_large hc).trans hn
  by_cases hm : m+4 ≤ 2*n
  · have ht := (bottom_iff hc hn hi ha hm).mp h
    rw [bottomTest,outer_six hs hk,outer_boundary (by omega) hs hk] at ht
    unfold outerFloor
    rcases ht with ⟨he,h⟩|⟨he,h⟩
    · rw [ite_eq_left h];omega
    rw [ite_eq_left h];split <;> omega
  by_cases he : m+3 = 2*n
  · rw [show m = 2*n-3 by omega] at h
    rcases (three_iff hc hn hi ha).mp h with h|h
    · unfold outerFloor;rw [ite_eq_left h];split_ifs <;> omega
    have hf : outerFour n k := Or.inl h
    unfold outerFloor;rw [ite_eq_left hf];split <;> omega
  unfold outerFloor;split_ifs <;> omega

theorem outer_minimum_of_two (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (hs : n ≤ 2*k+3)
    (h₂ : Attains n k (2*n-2)) :
    IsLeast {m | Attains n k m} (outerFloor n k) := by
  have hk := Hidden.hull_six hc hn ha
  have hl := (sevenThreshold_large hc).trans hn
  refine ⟨?_,fun m h => outer_lower hc hn hi ha hs h⟩
  change Attains n k (outerFloor n k)
  unfold outerFloor
  split
  next h =>
    apply (bottom_iff hc hn hi ha (by omega)).mpr
    exact Or.inl ⟨by omega,(outer_six hs hk).mpr h⟩
  split
  next h => exact (dense_boundary_iff hc hn hi ha).mpr ((outer_boundary (by omega) hs hk).mpr h)
  split
  next h => exact (three_iff hc hn hi ha).mpr (Or.inl h)
  exact h₂

theorem endpoint_minimum (hn : 10^15 ≤ n) (hi : 2 ≤ k)
    (ha : 2*k+2 ≤ n) (hs : n ≤ 2*k+3) : IsLeast {m | Attains n k m} (outerFloor n k) := by
  apply outer_minimum_of_two (by decide) (seven_two.trans hn) hi (by omega) hs
  apply Moving.multi_some (Moving.high_endpoint (by omega) ha (by omega) ?_)
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
  omega

theorem endpoint_rows (hn : 10^15 ≤ n) (hi : 2 ≤ k) :
    (n = 2*k+3 → IsLeast {m | Attains n k m}
      (if k%4 = 0 ∨ k%4 = 3 then 2*n-4 else 2*n-3)) ∧
    (n = 2*k+2 → IsLeast {m | Attains n k m}
      (if 4 ∣ k then 2*n-6 else if Even k then 2*n-4 else 2*n-2)) := by
  constructor
  · intro h
    have he := endpoint_minimum hn hi (by omega) (by omega)
    have h₁ : Odd n := Nat.odd_iff.mpr (by omega)
    simpa only [outerFloor,outerFour,Nat.not_even_iff_odd.mpr h₁,h₁,false_and,true_and,false_or,
      ite_false,ite_eq_left (by omega : 2*k+3 ≤ n)] using he
  intro h
  have he := endpoint_minimum hn hi (by omega) (by omega)
  have h₁ : Even n := Nat.even_iff.mpr (by omega)
  simpa only [outerFloor,outerFour,Nat.not_odd_iff_even.mpr h₁,h₁,true_and,false_and,or_false,
    ite_eq_right (by omega : ¬2*k+3 ≤ n)] using he

end Directions
