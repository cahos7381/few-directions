module

public import Lift30.Background.Structure.DenseSpectrum

/-!
# A uniform power-law hull bound and statements in ordinary geometric terms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

theorem hull_power (hn : 0 < n) (hh : 10^15*n^3 ≤ (n-k)^4) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*(n-k) :=
  convex_power (Nat.sub_le ..) hn hh

/-- The hull fraction may decay as a power of n. -/
theorem direction_full_dense (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^15*n^3 ≤ (n-k)^4) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+6 = 2*n ∧ Even n ∧ 4 ∣ k ∧ ¬(k%12 = 4 ∧ n = 2*k+6)) ∨
    (m+4 = 2*n ∧ (if 2*k+4 ≤ n then (Even n ∨
      (k%4 ≠ 1 ∧ ¬(k%12 = 2 ∧ n = 4*k+5) ∧ ¬(k%12 = 3 ∧ n = 2*k+7)) ∨
      (k%12 = 1 ∧ n = 4*k+7)) else
        (Even n ∧ Even k) ∨ (Odd n ∧ (k%4 = 0 ∨ k%4 = 3)))) ∨
    (m+3 = 2*n ∧ (2*k+3 ≤ n ∨ Even n ∧ Even k)) ∨
    (2*n ≤ m+2 ∧ m ≤ n.choose 2) := by
  obtain ⟨_,hc,hl,ha⟩ := hull_power hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_spectrum hc hl hi ha

theorem direction_minimum_dense (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^15*n^3 ≤ (n-k)^4) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m} (denseValue n k) := by
  obtain ⟨_,hc,hl,ha⟩ := hull_power hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_minimum hc hl hi ha

theorem direction_all_from_two (hn : 107520 < n) (hk : k+6 ≤ n) (hl : 2*n ≤ m+2) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔ m ≤ n.choose 2 := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact all_from_two hn hk hl

theorem direction_high_one (hk : k+6 ≤ n) (hl : 2*n ≤ m+1) (hu : m ≤ n.choose 2) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = 𝔠 := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact Moving.high_one hk hl hu

end Directions
