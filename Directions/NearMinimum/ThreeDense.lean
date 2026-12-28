module

public import Directions.NearMinimum.FarTangent

/-!
# Exact representability of 2n−3 directions for a positive hull fraction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

def threeTest (n k : ℕ) := 2*k+3 ≤ n ∨ Even n ∧ Even k

instance (n k : ℕ) : Decidable (threeTest n k) := by unfold threeTest;infer_instance

theorem Moving.three_many (hn : 5 ≤ n) (ha : k+5 ≤ n) (ht : threeTest n k) :
    Cardinal.mk (multiClasses n k (2*n-3)) = 𝔠 := by
  rcases ht with ht|⟨h₁,h₂⟩
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [show 2*(a+1)-3 = 2*a-1 by omega]
    rcases ht.eq_or_lt with he|he
    · exact end_three (by omega) (by omega)
    exact all_three_aux (by omega) (by omega)
  exact even_three_many (by rw [Nat.even_iff] at h₁;omega) h₁ ha h₂

theorem three_iff (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) :
    Attains n k (2*n-3) ↔ threeTest n k := by
  have hL := (sevenThreshold_large hc).trans hn
  refine ⟨?_,fun h => Moving.multi_some (Moving.three_many (by omega) (by have := hull_large hc hn ha; omega) h)⟩
  rintro ⟨P,rfl,hg,rfl,hm⟩
  exact Hidden.three_necessary hc hn hg (by omega) hi ha

theorem no_multi (h : ¬Attains n k m) : Cardinal.mk (multiClasses n k m) = 0 := by
  by_contra hn
  obtain ⟨_,P,hg,hP,hi,hm,_⟩ := mk_ne_zero_iff.mp hn
  exact h ⟨P,hP,hg,hi,hm⟩

theorem three_count (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) :
    Cardinal.mk (multiClasses n k (2*n-3)) = if threeTest n k then 𝔠 else 0 := by
  split
  next h =>
    have := (sevenThreshold_large hc).trans hn
    exact Moving.three_many (by omega) (by have := hull_large hc hn ha; omega) h
  next h => exact no_multi (mt (three_iff hc hn hi ha).mp h)

theorem direction_three_dense (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = 2*n-3) ↔
    2*k+3 ≤ n ∨ Even n ∧ Even k := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact three_iff hc hn hi ha

end Directions
