module

public import Lift30.Background.Structure.SkipMotion

/-!
# Full direction spectrum when a fixed fraction of the points are vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {C n k m : ℕ}

theorem Skip.window_of_odd (hn : 8 < n) (hk : k+6 ≤ n) (he : Even n) (ho : Odd k) :
    Window n ((k+1)/2) ∧ 2*((k+1)/2)-1 = k := by
  have hn' := Nat.even_iff.mp he
  have hk' := Nat.odd_iff.mp ho
  exact ⟨⟨he,hn,by omega,by omega⟩,by omega⟩

/-- Every number from 2n−1 upwards has continuum many classes with just
six hull vertices required. No large-n or density assumption. -/
theorem Moving.high_one (hk : k+6 ≤ n) (hl : 2*n ≤ m+1) (hu : m ≤ n.choose 2) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  by_cases hw : 2*n ≤ m ∨ Odd n ∨ Even k ∨ 2*k+2 ≤ n
  · exact high_six hk (by omega) hu hw
  rw [Nat.odd_iff,Nat.even_iff] at hw
  obtain ⟨a,he⟩ := Skip.window_of_odd (by omega) hk
    (Nat.even_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
  have h := a.many
  rwa [he,show 2*n-1 = m by omega] at h

theorem two_below (hn : 107520 < n) (hk : k+6 ≤ n) : Attains n k (2*n-2) := by
  by_cases hw : Odd n ∨ Even k ∨ 2*k+2 ≤ n
  · exact Moving.multi_some (Moving.high_six hk (by omega)
      (le_trans (Nat.sub_le ..) (choose_ge_two (by omega))) (Or.inr hw))
  rw [Nat.odd_iff,Nat.even_iff] at hw
  have he : Even n := Nat.even_iff.mpr (by omega)
  by_cases hj : k%4 = 3
  · exact Trim.three_mod_four he hj hk (by omega)
  obtain ⟨a,hr⟩ := Skip.window_of_odd (by omega) hk he (Nat.odd_iff.mpr (by omega))
  have h := a.attains hn (Nat.odd_iff.mpr (by omega))
  rwa [hr] at h

theorem all_from_two (hn : 107520 < n) (hk : k+6 ≤ n) (hl : 2*n ≤ m+2) :
    Attains n k m ↔ m ≤ n.choose 2 := by
  constructor
  · rintro ⟨P,rfl,_,_,rfl⟩;exact lines_le_choose P
  intro hu
  by_cases hm : 2*n ≤ m+1
  · exact Moving.multi_some (Moving.high_one hk hm hu)
  rw [show m = 2*n-2 by omega]
  exact two_below hn hk

def denseFour (n k : ℕ) : Prop :=
  if 2*k+4 ≤ n then fourTest n k else outerFour n k

instance (n k : ℕ) : Decidable (denseFour n k) := by unfold denseFour;infer_instance

def denseTest (n k m : ℕ) : Prop :=
  (m+6 = 2*n ∧ sixTest n k) ∨ (m+4 = 2*n ∧ denseFour n k) ∨
    (m+3 = 2*n ∧ threeTest n k) ∨ (2*n ≤ m+2 ∧ m ≤ n.choose 2)

def denseValue (n k : ℕ) :=
  if sixTest n k then 2*n-6 else if denseFour n k then 2*n-4
  else if threeTest n k then 2*n-3 else 2*n-2

theorem six_general (hn : 42 ≤ n) (hk : k+6 ≤ n) : Twin.Allowed n k ↔ sixTest n k := by
  by_cases ha : 2*k+4 ≤ n
  · exact six_test_iff hn ha
  rw [outer_six (by omega) hk,sixTest,Nat.even_iff]
  omega

theorem four_general (hn : 42 ≤ n) (hi : 2 ≤ k) (hk : k+6 ≤ n) :
    boundaryTest n k ↔ denseFour n k := by
  unfold denseFour
  split
  next h => exact four_test_iff hn hi h
  exact outer_boundary hn (by omega) hk

theorem dense_spectrum (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) : Attains n k m ↔ denseTest n k m := by
  have hy := Hidden.hull_six hc hn ha
  have hl := (sevenThreshold_large hc).trans hn
  unfold denseTest
  by_cases hm : m+4 ≤ 2*n
  · rw [bottom_iff hc hn hi ha hm,bottomTest,six_general (by omega) hy,
      four_general (by omega) hi hy]
    simp only [show m+3 ≠ 2*n by omega,show ¬2*n ≤ m+2 by omega,false_and,or_false]
  simp only [show m+6 ≠ 2*n by omega,show m+4 ≠ 2*n by omega,false_and,false_or]
  by_cases he : m+3 = 2*n
  · rw [and_iff_right he,or_iff_left (by omega : ¬(2*n ≤ m+2 ∧ m ≤ n.choose 2)),
      show m = 2*n-3 by omega]
    exact three_iff hc hn hi ha
  simp only [he,false_and,false_or,show 2*n ≤ m+2 by omega,true_and]
  exact all_from_two (by omega) hy (by omega)

theorem dense_minimum (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) : IsLeast {m | Attains n k m} (denseValue n k) := by
  have hl := (sevenThreshold_large hc).trans hn
  have hu := choose_ge_two (by omega : 5 ≤ n)
  constructor
  · apply (dense_spectrum hc hn hi ha).mpr
    unfold denseTest denseValue
    split
    next h => exact Or.inl ⟨by omega,h⟩
    split
    next h => exact Or.inr (Or.inl ⟨by omega,h⟩)
    split
    next h => exact Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  intro m hm
  have ht := (dense_spectrum hc hn hi ha).mp hm
  unfold denseValue
  rcases ht with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
  · rw [ite_eq_left h];omega
  · rw [ite_eq_left h];split <;> omega
  · rw [ite_eq_left h];split_ifs <;> omega
  split_ifs <;> omega

end Directions
