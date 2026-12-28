module

public import Directions.NearMinimum.MovingTriangle
public import Directions.NearMinimum.CountAll
public import Directions.NearMinimum.FullSpectrum

/-!
# Cardinality of every fibre of the direction count

The last finite count is 2n−4 whenever attainable. All integers
from 2n−3 to the maximum have continuum many affine classes. No
assumption beyond n ≥ 5 is needed for this latter assertion.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {n m : ℕ}

theorem continuum_classes (hn : 5 ≤ n) (hl : 2*n ≤ m+3) (hu : m ≤ n.choose 2) :
    Cardinal.mk (shapes n m) = 𝔠 := by
  rcases hl.eq_or_lt with h|h
  · rw [show m = 2*n-3 by omega]
    exact Moving.many_three hn
  exact Moving.many_high (by omega) (by omega) hu

theorem shapes_empty (hu : n.choose 2 < m) : shapes n m = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,_,rfl,_,_,rfl,_⟩
  exact hu.not_ge (lines_le_choose _)

theorem class_cardinal (hn : 60000 ≤ n) :
    Cardinal.mk (shapes n m) =
      if m+4 ≤ 2*n then (classCount n m : Cardinal)
      else if m ≤ n.choose 2 then 𝔠 else 0 := by
  split
  next hm =>
    obtain ⟨hf,he⟩ := count_through_four hn hm
    apply mk_set_eq_nat_iff_finset.mpr
    exact ⟨hf.toFinset,hf.coe_toFinset,
      by rw [← Set.ncard_coe_finset,hf.coe_toFinset,he]⟩
  next hm =>
    split
    next hu => exact continuum_classes (by omega) (by omega) hu
    next hu => rw [shapes_empty (by omega : n.choose 2 < m)];exact mk_eq_zero _

theorem infinite_classes_iff (hn : 60000 ≤ n) :
    (shapes n m).Infinite ↔ 2*n ≤ m+3 ∧ m ≤ n.choose 2 := by
  constructor
  · intro h
    constructor
    · by_contra! hm
      exact h (count_through_four hn (by omega : m+4 ≤ 2*n)).1
    by_contra! hu
    rw [shapes_empty hu] at h
    exact h Set.finite_empty
  rintro ⟨hl,hu⟩ hf
  have : Finite ↥(shapes n m) := hf
  have h := mk_lt_aleph0 ↥(shapes n m)
  rw [continuum_classes (by omega) hl hu] at h
  exact aleph0_lt_continuum.not_gt h

/-- A statement for every direction count in terms of the original geometric objects. -/
theorem direction_class_spectrum (hn : 60000 ≤ n) (m : ℕ) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card = n ∧
       (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
         ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
       (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
       {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
         L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
       A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} =
      if m+4 ≤ 2*n then (classCount n m : Cardinal)
      else if m ≤ n.choose 2 then 𝔠 else 0 := by
  rw [literal_shapes]
  exact class_cardinal hn

end Directions
