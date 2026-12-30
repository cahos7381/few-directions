/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotBound

/-!
# A uniform bound for unordered pairs without restricting the denominator
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

variable {c : ℝ} {A : Finset (ℚ × ℚ)}

theorem finite_subsets (hc : c≠0) (hA : (A:Set _) ⊆ solutions c) :
    A.card ≤ 4 ∧ (4 ≤ A.card → c=2 ∨ c= -2) := by
  let d (q : ℚ × ℚ) := q.1.den * q.2.den
  let h := ∏ q ∈ A, d q
  have hh : 0<h := prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hd (q) (hq : q∈A) : q.1.den ∣ h ∧ q.2.den ∣ h := by
    have hi := dvd_prod_of_mem d hq
    exact ⟨dvd_trans (dvd_mul_right _ _) hi,dvd_trans (dvd_mul_left _ _) hi⟩
  obtain ⟨ha,hb⟩ := bounded_order hc hh hA hd
  exact ⟨ha,fun hs => (hb hs).1⟩

theorem finite (hc : c≠0) : (solutions c).Finite := by
  by_contra hi
  obtain ⟨A,ha,hb⟩ := Set.Infinite.exists_subset_card_eq hi 5
  have := (finite_subsets hc ha).1
  omega

theorem at_most_four (hc : c≠0) :
    (solutions c).ncard ≤ 4 ∧ (4 ≤ (solutions c).ncard → c=2 ∨ c= -2) := by
  rw [Set.ncard_eq_toFinset_card _ (finite hc)]
  exact finite_subsets hc (by rw [(finite hc).coe_toFinset])

theorem at_most_three (hc : c≠0) (hp : c≠2) (hn : c≠ -2) : (solutions c).ncard ≤ 3 := by
  by_contra! h
  exact ((at_most_four hc).2 h).elim hp hn

end Cotangent
