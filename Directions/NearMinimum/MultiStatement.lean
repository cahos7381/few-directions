module

public import Directions.NearMinimum.TwinClass
public import Directions.Occupancy.Statement

/-!
# Multiple interior points and at most 2n−5 directions

Literal statements of the sharp gap, existence test and uniqueness.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Twin

variable {n k m C : ℕ}

theorem inner_as_set (P : Finset ℂ) :
    {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))} = ↑(innerPoints P) := by
  ext x
  exact mem_inner.symm

theorem multiple_spectrum (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hk : 2 ≤ k) (ha : n ≤ C*(n-k)) (hm : m+5 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧ General P ∧ (innerPoints P).card = k ∧
      (lines P).card = m) ↔ m+6 = 2*n ∧ Allowed n k := by
  constructor
  · rintro ⟨P,hc',hg,hk',hm'⟩
    have h : affineClass P ∈ multiClasses n k m := ⟨_,hg,hc',hk',hm',rfl⟩
    rw [multiple_classes hc hn hk ha hm] at h
    split at h
    · assumption
    exact (Set.notMem_empty _ h).elim
  rintro ⟨h,a⟩
  obtain ⟨hg,hn',hk',hm'⟩ := a.realize
  exact ⟨_,hn',hg,hk',by omega⟩

theorem direction_multiple_low {n k m : ℕ} (hn : 10^15 ≤ n) (hk : 2 ≤ k)
    (ha : 2*k ≤ n) (hm : m+5 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    m+6 = 2*n ∧ Even n ∧ 4 ∣ k ∧ (n = 2*k+6 → ¬3 ∣ (n-2)) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  change (∃ P : Finset ℂ, P.card = n ∧ General P ∧ (innerPoints P).card = k ∧
    (lines P).card = m) ↔ _
  rw [multiple_spectrum (by decide : 0 < 2) (seven_two.trans hn) hk (by omega) hm,Allowed]
  simp only [and_iff_right (by omega : k + 4 < n)]

theorem direction_multiple_unique {n k m : ℕ} (hn : 10^15 ≤ n) (hk : 2 ≤ k)
    (ha : 2*k ≤ n) (hm : m+5 ≤ 2*n) :
    Set.Subsingleton {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  change (multiClasses n k m).Subsingleton
  rw [multiple_classes (by decide : 0 < 2) (seven_two.trans hn) hk (by omega) hm]
  split <;> simp

/-- In the range away from the single arithmetic exception, every
positive multiple of four has the same sharp lower bound at even n. -/
theorem multiple_minimum (hn : 10^15 ≤ n) (he : Even n) (hk : 2 ≤ k)
    (hd : 4 ∣ k) (ha : 2*k+6 < n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧ General P ∧
      (innerPoints P).card = k ∧ (lines P).card = m} (2*n-6) := by
  have e := fun {m} (hm : m+5 ≤ 2*n) =>
    multiple_spectrum (by decide : 0 < 2) (seven_two.trans hn) hk (by omega) hm
  refine ⟨(e (by omega)).mpr ⟨by omega,he,hd,by omega,fun h => (ha.ne h.symm).elim⟩,?_⟩
  intro m hm
  by_contra! hl
  have := ((e (m := m) (by omega)).mp hm).1
  omega

end Directions
