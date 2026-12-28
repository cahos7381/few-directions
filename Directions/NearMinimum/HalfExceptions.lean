module

public import Directions.NearMinimum.HalfSpectrum

/-!
# The three exceptional lines for 2n−4 and the fourth for 2n−6

The finite test reduces to ordinary congruences modulo twelve.
The lines n=4k+5 and n=4k+7 already show that a direct extension
of the fixed-k rule past density one quarter fails in both directions.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {n k : ℕ}

def fourTest (n k : ℕ) : Prop :=
  Even n ∨ (k%4 ≠ 1 ∧ ¬(k%12 = 2 ∧ n = 4*k+5) ∧ ¬(k%12 = 3 ∧ n = 2*k+7)) ∨
    (k%12 = 1 ∧ n = 4*k+7)

instance (n k : ℕ) : Decidable (fourTest n k) := by unfold fourTest;infer_instance

def sixTest (n k : ℕ) : Prop :=
  Even n ∧ 4 ∣ k ∧ ¬(k%12 = 4 ∧ n = 2*k+6)

instance (n k : ℕ) : Decidable (sixTest n k) := by unfold sixTest;infer_instance

theorem six_test_iff (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) :
    Twin.Allowed n k ↔ sixTest n k := by
  unfold Twin.Allowed sixTest
  rw [Nat.even_iff]
  omega

namespace Solo

theorem sizes (h r : ℕ) :
    Twin.Short.defect h r = axNum h r + sideNum h r ∧
    ((axNum h r = 1 ∧ h%2 = 0 ∧ r%2 = 0) ∨ (axNum h r = 0 ∧ ¬(h%2 = 0 ∧ r%2 = 0))) ∧
    ((sideNum h r = 2 ∧ h = 4*r ∧ 3 ∣ h) ∨ (sideNum h r = 0 ∧ ¬(h = 4*r ∧ 3 ∣ h))) := by
  refine ⟨rfl,?_,?_⟩
  · simp only [axNum,Nat.even_iff]
    split <;> tauto
  unfold sideNum
  split <;> tauto

theorem Eligible.four (hi : 2 ≤ k) {t : Index} (e : Eligible n k t) : fourTest n k := by
  obtain ⟨d,i,j⟩ := t
  unfold Eligible at e
  simp only [order,stride] at e
  have hv := sizes (n+d-1) (k+i+j+1)
  rw [fourTest,Nat.even_iff]
  omega

theorem zero_eligible (hn : 42 ≤ n) (ha : 2*k+4 ≤ n)
    (h : Even n ∨ Even k) (he : ¬(n = 4*k+5 ∧ 3 ∣ n-1)) :
    Eligible n k (0,0,0) := by
  rw [Eligible]
  simp only [order,stride,Nat.add_zero]
  simp only [Nat.even_iff] at h
  have hv := sizes (n-1) (k+1)
  omega

theorem exceptional_eligible (hn : 42 ≤ n) (he : k%12 = 1) (hs : n = 4*k+7) :
    Eligible n k (2,0,1) := by
  rw [Eligible]
  simp only [order,stride,Nat.add_zero]
  have hv := sizes (n+2-1) (k+1+1)
  omega

end Solo

theorem Twin.Can.four (_hi : 2 ≤ k) (e : Twin.Can n k) : fourTest n k := by
  simp only [Twin.Can,Twin.step,Nat.even_iff,Nat.odd_iff] at e
  rw [fourTest,Nat.even_iff]
  omega

theorem Twin.positive (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) (e : Can n k) : 0 < twinCount n k := by
  rw [twinCount,ite_eq_left e,puncturedCount]
  simp only [Can,step,Nat.even_iff,Nat.odd_iff] at e
  split_ifs <;> omega

theorem four_test_iff (hn : 42 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    boundaryTest n k ↔ fourTest n k := by
  rw [boundaryTest,boundaryCount]
  constructor
  · rintro (h|h)
    · exact Or.inl h.1
    by_cases he : Twin.Can n k
    · exact he.four hi
    rw [Twin.twinCount,ite_eq_right he,add_zero] at h
    obtain ⟨t,ht⟩ := Finset.card_pos.mp h
    exact (Solo.eligible_mem.mp ht).four hi
  intro h
  have hs (t : Solo.Index) (ht : Solo.Eligible n k t) :
      0 < (Solo.indices n k).card + Twin.twinCount n k :=
    Nat.add_pos_left (card_pos.mpr ⟨t,Solo.eligible_mem.mpr ht⟩) _
  right
  by_cases he : Twin.Can n k
  · exact Nat.add_pos_right _ (Twin.positive hi ha he)
  by_cases hx : k%12 = 1 ∧ n = 4*k+7
  · exact hs _ (Solo.exceptional_eligible hn hx.1 hx.2)
  simp only [Twin.Can,Twin.step,Nat.even_iff,Nat.odd_iff] at he
  rw [fourTest,Nat.even_iff] at h
  have h1 : n%2 = 0 ∨ k%2 = 0 := by omega
  have h2 : ¬(n = 4*k+5 ∧ 3 ∣ n-1) := by
    rintro ⟨hc,hd⟩
    have hm : 3 ∣ k+1 := (show Nat.Coprime 3 4 by decide).dvd_of_dvd_mul_left
      (by rwa [show 4*(k+1) = n-1 by omega])
    have hk : k%4 = 2 := by omega
    have := Nat.mod_mod_of_dvd k (by decide : 4 ∣ 12)
    have := Nat.mod_mod_of_dvd k (by decide : 3 ∣ 12)
    omega
  exact hs _ (Solo.zero_eligible hn ha (by simpa only [Nat.even_iff] using h1) h2)


def halfValue (n k : ℕ) : ℕ :=
  if sixTest n k then 2*n-6 else if fourTest n k then 2*n-4 else 2*n-3

theorem half_minimum (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    IsLeast {m | Attains n k m} (halfValue n k) := by
  have h := half_min hn hi ha
  simpa only [halfMin,halfValue,six_test_iff (by omega : 42 ≤ n) ha,
    four_test_iff (by omega : 42 ≤ n) hi ha] using h

theorem half_iff (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) {m : ℕ} :
    Attains n k m ↔ (m+6 = 2*n ∧ sixTest n k) ∨ (m+4 = 2*n ∧ fourTest n k) ∨
      2*n ≤ m+3 ∧ m ≤ n.choose 2 := by
  have h := direction_spectrum_half (m := m) hn hi ha
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset,
    six_test_iff (by omega : 42 ≤ n) ha,four_test_iff (by omega : 42 ≤ n) hi ha] at h
  exact h

theorem direction_full_half {n k m : ℕ} (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+6 = 2*n ∧ Even n ∧ 4 ∣ k ∧ ¬(k%12 = 4 ∧ n = 2*k+6)) ∨
    (m+4 = 2*n ∧ (Even n ∨
      (k%4 ≠ 1 ∧ ¬(k%12 = 2 ∧ n = 4*k+5) ∧ ¬(k%12 = 3 ∧ n = 2*k+7)) ∨
      (k%12 = 1 ∧ n = 4*k+7))) ∨ (2*n ≤ m+3 ∧ m ≤ n.choose 2) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact half_iff hn hi ha

theorem half_exceptional_minima (hk : 10^15 ≤ k) :
    (k%12 = 1 → IsLeast {m | Attains (4*k+7) k m} (2*(4*k+7)-4)) ∧
    (k%12 = 2 → IsLeast {m | Attains (4*k+5) k m} (2*(4*k+5)-3)) ∧
    (k%12 = 3 → IsLeast {m | Attains (2*k+7) k m} (2*(2*k+7)-3)) ∧
    (k%12 = 4 → IsLeast {m | Attains (2*k+6) k m} (2*(2*k+6)-4)) := by
  have h (n : ℕ) (ha : 2*k+4 ≤ n) := half_minimum (by omega : 10^15 ≤ n) (by omega : 2 ≤ k) ha
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_,fun he => ?_⟩
  · have ht := h (4*k+7) (by omega)
    rwa [halfValue,ite_eq_right (by unfold sixTest;rw [Nat.even_iff];omega),
      ite_eq_left (by unfold fourTest;omega)] at ht
  · have ht := h (4*k+5) (by omega)
    rwa [halfValue,ite_eq_right (by unfold sixTest;rw [Nat.even_iff];omega),
      ite_eq_right (by unfold fourTest;rw [Nat.even_iff];omega)] at ht
  · have ht := h (2*k+7) (by omega)
    rwa [halfValue,ite_eq_right (by unfold sixTest;rw [Nat.even_iff];omega),
      ite_eq_right (by unfold fourTest;rw [Nat.even_iff];omega)] at ht
  have ht := h (2*k+6) (by omega)
  rwa [halfValue,ite_eq_right (by unfold sixTest;omega),
    ite_eq_left (by unfold fourTest;rw [Nat.even_iff];omega)] at ht

end Directions
