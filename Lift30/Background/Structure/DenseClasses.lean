module

public import Lift30.Background.Structure.PolarCensus

/-!
# Complete affine class counts with a power-law hull bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

/-- The sole additional finite level of the dense spectrum. -/
def denseCard (n k m : ℕ) : Cardinal :=
  if m+2 = 2*n ∧ Even n ∧ Odd k ∧ n ≤ 2*k then (Polar.census n k : Cardinal)
  else endpointCard n k m

theorem dense_count (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) : Cardinal.mk (multiClasses n k m) = denseCard n k m := by
  unfold denseCard
  split
  next h =>
    obtain ⟨hm,he,ho,hk⟩ := h
    rw [show m = 2*n-2 by omega]
    obtain ⟨hf,hs⟩ := Polar.exact hc hn hi ha ⟨he,ho,hk⟩
    exact finite_mk hf hs
  next h =>
    by_cases ht : 2*n ≤ m+1
    · unfold endpointCard
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      split
      next hu => exact Moving.high_one (Hidden.hull_six hc hn ha) ht hu
      next hu => rw [multi_empty k (by omega : n.choose 2 < m)];exact mk_eq_zero _
    apply dense_count_almost hc hn hi ha
    simp only [Nat.odd_iff,Nat.even_iff] at h ⊢
    omega

theorem direction_class_dense (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^15*n^3 ≤ (n-k)^4) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = denseCard n k m := by
  obtain ⟨_,hc,hl,ha⟩ := hull_power hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_count hc hl hi ha

theorem direction_two_finite (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^15*n^3 ≤ (n-k)^4)
    (he : Even n) (ho : Odd k) (hk : n ≤ 2*k) :
    (multiClasses n k (2*n-2)).Finite ∧ (multiClasses n k (2*n-2)).ncard = Polar.census n k ∧
      0 < Polar.census n k ∧ Polar.census n k ≤ n^3+n^2 := by
  obtain ⟨_,hc,hl,ha⟩ := hull_power hn hh
  obtain ⟨hf,hs⟩ := Polar.exact hc hl hi ha ⟨he,ho,hk⟩
  refine ⟨hf,hs,?_,Polar.census_le hn k⟩
  have ht := (sevenThreshold_large hc).trans hl
  obtain ⟨P,hP,hg,hk,hm⟩ := two_below (by omega) (Hidden.hull_six hc hl ha)
  rw [←hs]
  exact (Set.ncard_pos hf).mpr ⟨_,P,hg,hP,hk,hm,rfl⟩

end Directions
