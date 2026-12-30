module

public import Directions.NearMinimum.ManyInterior

/-!
# High direction counts and the last possible gaps above one half
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {n k m C : ℕ}

theorem Trim.three_mod_four (he : Even n) (hk : k%4 = 3) (hl : k+6 ≤ n)
    (hd : n ≤ 2*k) : Attains n k (2*n-2) := by
  let l := (k+1)/2
  have hne := Nat.even_iff.mp he
  have h₁ : 2*l = k+1 := by unfold l;omega
  have a : Twin.Admissible n (l+1) :=
    ⟨⟨by omega,by omega⟩,he,Nat.odd_iff.mpr (by omega),fun h => by omega⟩
  have w := Moving.regular_focus (show 2*l+3 ≤ n by omega)
  obtain ⟨A,ha,hc,hs⟩ := Trim.choose w a.pos he (by omega : 1 ≤ l) (by omega : 0 ≤ 1)
    (by omega : 2*l+4+2*1 ≤ n) (k := k) (by omega)
  have hr := OneLayer.of_dense a.pos ha.sub (by omega)
  have ht := ha.valid (by omega) hr a.valid hs
  rwa [show A.card+2 = n by omega] at ht

theorem direction_high_six (hk : k+6 ≤ n) (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2)
    (hw : 2*n ≤ m ∨ Odd n ∨ Even k ∨ 2*k+2 ≤ n) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = 𝔠 := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact Moving.high_six hk hl hu hw

theorem choose_ge_two (hn : 5 ≤ n) : 2*n ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
  omega

theorem dense_minimum_almost (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (hs : n ≤ 2*k+3) (hw : Odd n ∨ k%4 ≠ 1 ∨ 2*k+2 ≤ n) :
    IsLeast {m | Attains n k m} (outerFloor n k) := by
  have hk := Hidden.hull_six hc hn ha
  apply outer_minimum_of_two hc hn hi ha hs
  by_cases he : Odd n ∨ Even k ∨ 2*k+2 ≤ n
  · exact Moving.multi_some (Moving.high_six hk (by omega)
      (le_trans (Nat.sub_le ..) (choose_ge_two (by omega))) (Or.inr he))
  rw [Nat.odd_iff,Nat.even_iff] at he
  rw [Nat.odd_iff] at hw
  exact Trim.three_mod_four (Nat.even_iff.mpr (by omega)) (by omega) hk (by omega)

theorem dense_spectrum_almost (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hw : 2*n ≤ m ∨ m+3 ≤ 2*n ∨ Odd n ∨ Even k ∨ 2*k+2 ≤ n) :
    Attains n k m ↔ endpointTest n k m := by
  have hk := Hidden.hull_six hc hn ha
  unfold endpointTest
  split
  next hm => exact bottom_iff hc hn hi ha hm
  split
  next hm => rw [show m = 2*n-3 by omega];exact three_iff hc hn hi ha
  constructor
  · rintro ⟨P,rfl,_,_,rfl⟩;exact lines_le_choose P
  intro hu
  have hv : ¬m+3 ≤ 2*n := by omega
  exact Moving.multi_some (Moving.high_six hk (by omega) hu (by tauto))

theorem dense_count_almost (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hw : 2*n ≤ m ∨ m+3 ≤ 2*n ∨ Odd n ∨ Even k ∨ 2*k+2 ≤ n) :
    Cardinal.mk (multiClasses n k m) = endpointCard n k m := by
  have hk := Hidden.hull_six hc hn ha
  unfold endpointCard
  split
  next hm => exact bottom_card hc hn hi ha hm
  split
  next hm => rw [show m = 2*n-3 by omega];exact three_count hc hn hi ha
  split
  next hu =>
    have hv : ¬m+3 ≤ 2*n := by omega
    exact Moving.high_six hk (by omega) hu (by tauto)
  next hu => rw [multi_empty k (by omega : n.choose 2 < m)];exact mk_eq_zero _

end Directions
