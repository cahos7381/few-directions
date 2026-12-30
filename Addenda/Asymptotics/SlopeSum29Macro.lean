module

public import Addenda.Asymptotics.SlopeSum29Example

/-!
# The sharp threshold for additive growth of slopes

For any fixed ratio below two, adding an arbitrary real set of linear
size to the set of slopes gives superlinear growth. Both the number of
points required and the growth are uniform over all nonvertical charts.
The standard parabola shows why the strict restriction on the ratio is
necessary.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions

open scoped Classical Pointwise

open SlopeSum

/-- Mixed real sumsets grow superlinearly for every fixed c < 2. -/
theorem jamison_slope_sum_growth {c : ℝ} (hc : c < 2) (K : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card →
      ∀ T : Finset ℝ, P.card ≤ K*T.card →
        K*P.card < (slopeSet P+T).card := by
  obtain ⟨N,h⟩ := more hc (show 4 ≤ K+4 by omega)
  obtain ⟨M,g⟩ := chief_more hc (show 0 < K+4 by omega)
  refine ⟨N+M,fun P hp hn hm T ht => ?_⟩
  have hK : K ≤ K+4 := by omega
  have ht' := ht.trans (Nat.mul_le_mul_right _ hK)
  apply (Nat.mul_le_mul_right P.card hK).trans_lt
  by_cases h₀ : Chief P 2
  · exact g P hp (by omega) hm h₀ T ht'
  exact h P hp (by omega) hm h₀ T ht'

/-- In particular both additive doubling and additive difference ratios
tend to infinity, with the number of slopes as denominator. -/
theorem jamison_slope_doubling {c : ℝ} (hc : c < 2) (K : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card →
      K*(slopeSet P).card < (slopeSet P+slopeSet P).card ∧
      K*(slopeSet P).card < (slopeSet P-slopeSet P).card := by
  obtain ⟨N,h⟩ := jamison_slope_sum_growth hc (2*K+4)
  refine ⟨N+2,fun P hp hn hm => ?_⟩
  have hl : (slopeSet P).card ≤ 2*P.card := by
    rw [Turn.slope_count hp]
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  have ht := (many_labels hp (by omega)).trans
    (Nat.mul_le_mul_right _ (show 4 ≤ 2*K+4 by omega))
  have hu : K*(slopeSet P).card ≤ (2*K+4)*P.card := by
    linarith only [Nat.mul_le_mul_left K hl]
  constructor
  · exact hu.trans_lt (h P hp (by omega) hm _ ht)
  rw [sub_eq_add_neg]
  exact hu.trans_lt (h P hp (by omega) hm _ (by rwa [card_neg]))

/-- At ratio tending to two the mixed sum, self sum and difference set
can simultaneously have linear size, even with n distinct summands. -/
theorem jamison_slope_sum_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Finset ℂ) (T : Finset ℝ), Wiring.Regular P ∧ P.card = n ∧
      T.card = n ∧ (lines P).card = 2*n-3 ∧
      (slopeSet P+T).card ≤ 3*n ∧
      (slopeSet P+slopeSet P).card ≤ 4*n ∧
      (slopeSet P-slopeSet P).card ≤ 4*n := by
  refine ⟨parSet n,ladder n,par_regular (parSet_on n),parSet_card n,ladder_card n,
    par_count hn,?_,?_,?_⟩
  · have h := card_le_card ((Finset.add_subset_add (par_sub n) (Subset.refl _)).trans
      (ladder_add (2*n) n))
    rw [ladder_card] at h
    omega
  · have h := card_le_card ((Finset.add_subset_add (par_sub n) (par_sub n)).trans
      (ladder_add (2*n) (2*n)))
    rw [ladder_card] at h
    omega
  have h := (card_le_card ((Finset.sub_subset_sub (par_sub n) (par_sub n)).trans
    (ladder_sub (2*n) (2*n)))).trans card_image_le
  rw [ladder_card] at h
  omega

end Directions
