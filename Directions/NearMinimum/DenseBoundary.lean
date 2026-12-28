module

public import Directions.NearMinimum.BoundaryList

/-!
# Prescribing a positive density of convex hull vertices

Through 2n−4 the spectrum and cardinality formulas require only a
positive density of hull vertices. The cutoff depends on the density.
The case of even n and even k has continuum many classes at equality.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

theorem hull_large (hc : 0 < C) (hn : sevenThreshold C ≤ n) (ha : n ≤ C*(n-k)) :
    k+6 ≤ n := by
  by_contra! he
  have ht : C*5 < sevenThreshold C := by
    exact lt_of_lt_of_le (by omega) (threshold_base hc)
  have hv := Nat.mul_le_mul_left C (show n-k ≤ 5 by omega)
  omega

def boundaryTest (n k : ℕ) : Prop :=
  (Even n ∧ Even k) ∨ 0 < boundaryCount n k

instance (n k : ℕ) : Decidable (boundaryTest n k) := by unfold boundaryTest;infer_instance

def boundaryCard (n k : ℕ) : Cardinal :=
  if Even n ∧ Even k then 𝔠 else boundaryCount n k

theorem dense_boundary_iff (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) :
    Attains n k (2*n-4) ↔ boundaryTest n k := by
  have hl := (sevenThreshold_large hc).trans hn
  unfold boundaryTest
  by_cases h : Even n ∧ Even k
  · exact iff_of_true (Moving.multi_some (Moving.even_four_many (by omega)
      h.1 (by have := hull_large hc hn ha;omega) h.2)) (Or.inl h)
  rw [or_iff_right h]
  exact boundary_iff hc hn hi ha (by rw [←Nat.not_even_iff_odd,←Nat.not_even_iff_odd];tauto)

theorem dense_boundary_card (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) :
    Cardinal.mk (multiClasses n k (2*n-4)) = boundaryCard n k := by
  have hl := (sevenThreshold_large hc).trans hn
  unfold boundaryCard
  split
  next h => exact Moving.even_four_many (by omega) h.1 (by have := hull_large hc hn ha;omega) h.2
  next h =>
    obtain ⟨hf,ht⟩ := boundary_count hc hn hi ha
      (by rw [←Nat.not_even_iff_odd,←Nat.not_even_iff_odd];tauto)
    exact finite_mk hf ht


instance (n k : ℕ) : Decidable (Twin.Allowed n k) := by unfold Twin.Allowed;infer_instance

def bottomTest (n k m : ℕ) :=
  (m+6 = 2*n ∧ Twin.Allowed n k) ∨ (m+4 = 2*n ∧ boundaryTest n k)

def bottomCard (n k m : ℕ) : Cardinal :=
  if m+4 = 2*n then boundaryCard n k
  else if m+6 = 2*n ∧ Twin.Allowed n k then 1 else 0

theorem bottom_iff (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hm : m+4 ≤ 2*n) :
    Attains n k m ↔ bottomTest n k m := by
  unfold bottomTest
  by_cases h : m+4 = 2*n
  · rw [or_iff_right (by omega : ¬(m+6 = 2*n ∧ Twin.Allowed n k)),
      and_iff_right h,show m = 2*n-4 by omega]
    exact dense_boundary_iff hc hn hi ha
  rw [or_iff_left (fun h' => h h'.1)]
  exact multiple_spectrum hc hn hi ha (by omega)

theorem bottom_card (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hm : m+4 ≤ 2*n) :
    Cardinal.mk (multiClasses n k m) = bottomCard n k m := by
  unfold bottomCard
  split
  next he =>
    rw [show m = 2*n-4 by omega]
    exact dense_boundary_card hc hn hi ha
  rw [multiple_classes hc hn hi ha (by omega : m+5 ≤ 2*n)]
  by_cases he : m+6 = 2*n ∧ Twin.Allowed n k
  · simp [he]
  simp [he]

theorem direction_count_dense {C n k m : ℕ} (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hm : m+4 ≤ 2*n) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = bottomCard n k m := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact bottom_card hc hn hi ha hm

end Directions
