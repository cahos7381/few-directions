module

public import Directions.NearMinimum.GapFour
public import Directions.NearMinimum.CircleRange
public import Directions.NearMinimum.SwitchedRim

/-!
# The full spectrum with one interior point

The criterion is necessary at the explicit large threshold. All counts
from 2n−3 through the largest possible count occur already for n ≥ 5.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {n m : ℕ}

theorem realize_three (hn : 5 ≤ n) : 2*n-3 ∈ spectrum n := by
  by_cases h5 : n = 5
  · subst n
    obtain ⟨g,hg,hr⟩ := Phase.even_generator (a := 4) (by decide) (by decide)
    have hf : Phase.Choice 4 id := fun _ _ => Or.inl rfl
    exact hf.realize hg hr (by decide) (fun _ _ => rfl) (by decide : 2*4-1 < 2*4)
      (fun _ hj => Phase.identity_hit (by decide) (by decide) hj)
  by_cases h6 : n = 6
  · subst n
    obtain ⟨P,hc,hg,hi,hd,_⟩ := upper_all (show 6 ≤ 6 by decide)
    exact ⟨P,0,hc,hg,hi,hd⟩
  have h := Phase.one_gap (a := n-1) (by omega)
  rwa [show 2*(n-1)-1 = 2*n-3 by omega,Nat.sub_add_cancel (by omega)] at h

theorem spectrum_le_choose (h : m ∈ spectrum n) : m ≤ n.choose 2 := by
  obtain ⟨P,_,rfl,_,_,rfl⟩ := h
  exact lines_le_choose P

theorem spectrum_high (hn : 5 ≤ n) (hm : 2*n ≤ m+3) :
    m ∈ spectrum n ↔ m ≤ n.choose 2 := by
  refine ⟨spectrum_le_choose,fun hu => ?_⟩
  rcases hm.eq_or_lt with h|h
  · rw [show m = 2*n-3 by omega]
    exact realize_three hn
  exact high_range (by omega) (by omega) hu

theorem full_spectrum (hn : 60000 ≤ n) :
    m ∈ spectrum n ↔
    m ≤ n.choose 2 ∧
      (2*n ≤ m+3 ∨
       (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
       (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2)) := by
  by_cases hm : 2*n ≤ m+3
  · rw [spectrum_high (by omega) hm]
    simp only [hm,true_or,and_true]
  have he := spectrum_through_four hn (m := m) (by omega)
  exact ⟨fun h => ⟨spectrum_le_choose h,Or.inr (he.mp h)⟩,
    fun h => he.mpr (h.2.resolve_left hm)⟩

/-- All values, using just points, real lines, the convex hull and arithmetic. -/
theorem direction_spectrum_complete {n m : ℕ} (hn : 60000 ≤ n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    m ≤ n.choose 2 ∧
      (2*n ≤ m+3 ∨
       (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
       (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2)) := by
  have he := full_spectrum (m := m) hn
  rw [← literal_spectrum] at he
  exact he

/-- The entire upper interval has a small threshold. -/
theorem direction_spectrum_high {n m : ℕ} (hn : 5 ≤ n) (hm : 2*n ≤ m+3) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    m ≤ n.choose 2 := by
  have he := spectrum_high hn hm
  rw [← literal_spectrum] at he
  exact he


/-- No large threshold is needed for the sufficient direction. -/
theorem spectrum_construct (hn : 6 ≤ n) (h :
    m ≤ n.choose 2 ∧
      (2*n ≤ m+3 ∨
       (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
       (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2))) :
    m ∈ spectrum n := by
  by_cases hi : 2*n ≤ m+3
  · exact (spectrum_high (by omega) hi).mpr h.1
  rcases h.2.resolve_left hi with ⟨he,hf⟩|hp
  · rw [show m = 2*n-4 by omega]
    exact realize_four hn hf
  obtain ⟨q,k,hf⟩ := feasible_prime_iff.mpr hp
  have ho := Nat.odd_iff.mp hp.1
  exact hf.mem (by omega)

/-- Literal form of the sufficient direction for every n ≥ 6. -/
theorem direction_spectrum_sufficient {n m : ℕ} (hn : 6 ≤ n) (h :
    m ≤ n.choose 2 ∧
      (2*n ≤ m+3 ∨
       (m+4 = 2*n ∧ (Even n ∨ 5 ∣ n)) ∨
       (Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m+m/p+2))) :
    ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m := by
  have he := spectrum_construct hn h
  rw [← literal_spectrum] at he
  exact he

end Directions
