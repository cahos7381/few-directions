module

public import Directions.Occupancy.FourGeometry
public import Directions.NearMinimum.PentagonModel

/-!
# Exact arithmetic criterion for 2n−4 and the whole range below it

The boundary value requires an additional disjunct, since it is even.
All the earlier values are still described by the prime criterion.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {m n : ℕ}

theorem spectrum_four (hn : 60000 ≤ n) (hm : m+4 = 2*n) :
    m ∈ spectrum n ↔ Even n ∨ 5 ∣ n := by
  constructor
  · rintro ⟨P,p,rfl,hg,hi,rfl⟩
    exact four_necessary hn hg hi hm
  intro he
  rw [show m = 2*n-4 by omega]
  exact realize_four (by omega) he

theorem spectrum_through_four (hn : 60000 ≤ n) (hm : m+4 ≤ 2*n) :
    m ∈ spectrum n ↔
      (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
      (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2) := by
  rcases hm.eq_or_lt with h|h
  · rw [spectrum_four hn h, Nat.odd_iff]
    have hne : m % 2 ≠ 1 := by omega
    simp only [h,true_and,hne,false_and,or_false]
  rw [spectrum_prime_five hn (by omega)]
  simp only [h.ne,false_and,false_or]

/-- Exact test at the even boundary, in terms of standard real geometry. -/
theorem direction_boundary_four {n : ℕ} (hn : 60000 ≤ n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = 2*n-4) ↔
    Even n ∨ 5 ∣ n := by
  have he := spectrum_four hn (m := 2*n-4) (by omega)
  rw [← literal_spectrum] at he
  exact he

/-- A single statement giving the entire spectrum up to and including 2n−4. -/
theorem direction_spectrum_four {n m : ℕ} (hn : 60000 ≤ n) (hm : m+4 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
    (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2) := by
  have he := spectrum_through_four hn hm
  rw [← literal_spectrum] at he
  exact he

end Directions
