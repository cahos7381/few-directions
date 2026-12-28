module

public import Directions.NearMinimum.DenseBoundary

/-!
# Complete spectrum and class counts up to nearly half interior points

All the lower arithmetic exceptions are retained, even for ratios
approaching one quarter or one half. The high interval has no gaps.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {n k m : ℕ}

def halfTest (n k m : ℕ) :=
  if m+4 ≤ 2*n then bottomTest n k m else m ≤ n.choose 2

instance (n k m : ℕ) : Decidable (halfTest n k m) := by
  unfold halfTest bottomTest
  split <;> infer_instance

def halfCard (n k m : ℕ) : Cardinal :=
  if m+4 ≤ 2*n then bottomCard n k m else if m ≤ n.choose 2 then 𝔠 else 0

def halfMin (n k : ℕ) :=
  if Twin.Allowed n k then 2*n-6
  else if boundaryTest n k then 2*n-4 else 2*n-3

theorem half_spectrum (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    Attains n k m ↔ halfTest n k m := by
  unfold halfTest
  split
  next hm => exact bottom_iff (by decide : 0 < 2) (seven_two.trans hn) hi (by omega) hm
  constructor
  · rintro ⟨P,rfl,hg,_,rfl⟩
    exact lines_le_choose P
  intro hu
  exact Moving.multi_some (Moving.all_high_from_three (by omega) ha (by omega) hu)

theorem half_count (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    Cardinal.mk (multiClasses n k m) = halfCard n k m := by
  unfold halfCard
  split
  next hm => exact bottom_card (by decide : 0 < 2) (seven_two.trans hn) hi (by omega) hm
  split
  next hu => exact Moving.all_high_from_three (by omega) ha (by omega) hu
  next hu => rw [multi_empty k (by omega : n.choose 2 < m)];exact mk_eq_zero _

theorem half_min (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    IsLeast {m | Attains n k m} (halfMin n k) := by
  have hu : 2*n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
    omega
  constructor
  · apply (half_spectrum hn hi ha).mpr
    unfold halfTest bottomTest halfMin
    split_ifs <;> first | omega | exact Or.inl ⟨by omega,by assumption⟩ |
      exact Or.inr ⟨by omega,by assumption⟩
  intro m hm
  have ht := (half_spectrum hn hi ha).mp hm
  unfold halfTest bottomTest at ht
  unfold halfMin
  split at ht
  · rcases ht with ⟨_,h⟩|⟨_,h⟩
    · rw [ite_eq_left h];omega
    rw [ite_eq_left h];split <;> omega
  split_ifs <;> omega

theorem direction_spectrum_half {n k m : ℕ} (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+6 = 2*n ∧ Twin.Allowed n k) ∨ (m+4 = 2*n ∧ boundaryTest n k) ∨
    (2*n ≤ m+3 ∧ m ≤ n.choose 2) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  change Attains n k m ↔ _
  rw [half_spectrum hn hi ha,halfTest]
  unfold bottomTest
  split
  next h =>
    rw [←or_assoc,or_iff_left (by omega : ¬(2*n ≤ m+3 ∧ m ≤ n.choose 2))]
  next h =>
    simp only [show m+6 ≠ 2*n by omega, show m+4 ≠ 2*n by omega,
      show 2*n ≤ m+3 by omega,false_and,false_or,true_and]

theorem direction_count_half {n k m : ℕ} (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = halfCard n k m := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact half_count hn hi ha

end Directions
