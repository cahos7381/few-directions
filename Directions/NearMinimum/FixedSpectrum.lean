module

public import Directions.NearMinimum.TwinMotion
public import Directions.NearMinimum.FullSpectrum

/-!
# Direction spectra at each prescribed number of interior points

For k ≥ 2 and n large in terms of k, the interval starting at
2n−3 is complete. The next number can be missing, 2n−5 is always
missing, and at most one even smaller number occurs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {n k m : ℕ}

theorem multi_four_iff (hn : 10^15 ≤ n) (hk : 2 ≤ k) (ha : 4*k+37 < n) :
    Attains n k (2*n-4) ↔ Even n ∨ k%4 ≠ 1 := by
  refine ⟨?_,multi_four (by omega)⟩
  rintro ⟨P,hc,hg,hi,hm⟩
  by_cases he : Even n
  · exact Or.inl he
  have ho : Odd P.card := hc.symm ▸ Nat.not_even_iff_odd.mp he
  exact Or.inr (hi ▸ odd_multiple_residue (by omega) hg ho (by omega) (by omega) (by omega))

theorem multi_six_iff (hn : 10^15 ≤ n) (hk : 2 ≤ k) (ha : 4*k+37 < n)
    (hm : m+5 ≤ 2*n) : Attains n k m ↔ m+6 = 2*n ∧ Even n ∧ 4 ∣ k := by
  unfold Attains
  rw [multiple_spectrum (by decide : 0 < 2) (seven_two.trans hn) hk (by omega) hm,Twin.Allowed]
  simp only [and_iff_right (by omega : k+4 < n),show n ≠ 2*k+6 by omega,
    false_implies, and_true]

def multiCriterion (n k m : ℕ) :=
  m ≤ n.choose 2 ∧ (2*n ≤ m+3 ∨ (m+4 = 2*n ∧ (Even n ∨ k%4 ≠ 1)) ∨
    (m+6 = 2*n ∧ Even n ∧ 4 ∣ k))

theorem multi_complete (hn : 10^15 ≤ n) (hk : 2 ≤ k) (ha : 4*k+37 < n) :
    Attains n k m ↔ multiCriterion n k m := by
  constructor
  · intro h
    obtain ⟨P,hc,hg,hi,hm⟩ := h
    refine ⟨by rw [←hc,←hm];exact lines_le_choose P,?_⟩
    by_cases hl : 2*n ≤ m+3
    · exact Or.inl hl
    have h' : Attains n k m := ⟨P,hc,hg,hi,hm⟩
    by_cases he : m+4 = 2*n
    · exact Or.inr (Or.inl ⟨he,(multi_four_iff hn hk ha).mp (by rwa [←show m = 2*n-4 by omega])⟩)
    exact Or.inr (Or.inr ((multi_six_iff hn hk ha (by omega)).mp h'))
  rintro ⟨hu,hl|⟨he,hf⟩|hs⟩
  · exact Moving.multi_some (Moving.all_high_from_three (by omega) (by omega) hl hu)
  · rw [show m = 2*n-4 by omega]
    exact (multi_four_iff hn hk ha).mpr hf
  exact (multi_six_iff hn hk ha (by omega)).mpr hs

theorem direction_spectrum_multiple {n k m : ℕ}
    (hn : 10^15 ≤ n) (hk : 2 ≤ k) (ha : 4*k+37 < n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    m ≤ n.choose 2 ∧ (2*n ≤ m+3 ∨ (m+4 = 2*n ∧ (Even n ∨ k%4 ≠ 1)) ∨
      (m+6 = 2*n ∧ Even n ∧ 4 ∣ k)) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact multi_complete hn hk ha

/-- This direction does not use any asymptotic reduction. -/
theorem multi_sufficient (hn : 4*k+7 < n) (hm : multiCriterion n k m) :
    Attains n k m := by
  rcases hm with ⟨hu,hl|⟨he,hf⟩|⟨he,hn',hk'⟩⟩
  · exact Moving.multi_some (Moving.all_high_from_three (by omega) (by omega) hl hu)
  · rw [show m = 2*n-4 by omega]
    exact multi_four hn hf
  have ha : Twin.Allowed n k := ⟨hn',hk',by omega,fun h => by omega⟩
  obtain ⟨hg,hc,hi,hm⟩ := ha.realize
  exact ⟨_,hc,hg,hi,by omega⟩

theorem fixed_spectrum (hn : 10^15 ≤ n) (ha : 4*k+37 < n) :
    Attains n k m ↔
      if k = 0 then n ≤ m ∧ m ≤ n.choose 2
      else if k = 1 then
        m ≤ n.choose 2 ∧ (2*n ≤ m+3 ∨ (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
          (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2))
      else multiCriterion n k m := by
  split
  next h => rw [h];exact convex_spectrum (by omega)
  split
  next h =>
    rw [h,single_spectrum]
    exact full_spectrum (by omega)
  exact multi_complete hn (by omega) ha


theorem multiClasses_cardinal_high (hn : 5 ≤ n) (ha : 2*k+4 ≤ n)
    (hu : m ≤ n.choose 2)
    (hl : 2*n ≤ m+3 ∨ (m+4 = 2*n ∧ Even n ∧ Even k)) :
    Cardinal.mk (multiClasses n k m) = Cardinal.continuum := by
  rcases hl with h|⟨h,he,hk⟩
  · exact Moving.all_high_from_three hn ha h hu
  rw [show m = 2*n-4 by omega]
  have hn' := Nat.even_iff.mp he
  exact Moving.even_four_many (by omega) he (by omega) hk

theorem direction_continuum_fixed {n k m : ℕ} (hn : 5 ≤ n) (ha : 2*k+4 ≤ n)
    (hu : m ≤ n.choose 2)
    (hl : 2*n ≤ m+3 ∨ (m+4 = 2*n ∧ Even n ∧ Even k)) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = Cardinal.continuum := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact multiClasses_cardinal_high hn ha hu hl

end Directions
