/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.CapLinear

/-!
# Bounded collinearity on an arbitrary positive fraction of the points
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift

variable {D J L k n : ℕ} {P X Y A : Finset ℂ} {T G : Finset (Finset ℂ)}

/-- A single positive-density subset of bounded collinearity suffices. -/
theorem bounded_dense (D L J : ℕ) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ∀ X ⊆ P, LineBound X L → P.card ≤ J*X.card → ArbitraryChief P D := by
  obtain ⟨M,hM⟩ := bounded_chief (D*J) L (hd.trans (Nat.le_mul_of_pos_right D hj))
  obtain ⟨N,hN⟩ := linear_chief.dense hd (show 0 < J*2 by positivity)
  refine ⟨N + J*(M+4*(D*J)+4),?_⟩
  intro P hn hm X hs hb hx
  have hl : M+4*(D*J)+4 ≤ X.card :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_left ..).trans (hn.trans hx)) hj
  have hc : (lines X).card ≤ D*J*X.card := by
    have hm' : (lines X).card ≤ (lines P).card := by
      rw [card_lines,card_lines]
      exact card_le_card (codes_mono hs)
    rw [mul_assoc]
    exact hm'.trans (hm.trans (Nat.mul_le_mul_left _ hx))
  obtain ⟨A,hA,hg,_,ha,_⟩ := hM X hb (by omega) hc
  apply hN P (by omega) hm A (hA.trans hs) hg
  rw [mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left J (by omega))

/-- Every positive-density subset has any prescribed collinear pattern size
unless the whole set has a principal conic. -/
theorem dense_line (D k J : ℕ) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ¬ArbitraryChief P D →
      ∀ X ⊆ P, P.card ≤ J*X.card →
        ∃ A ⊆ X, A.card = k ∧ Collinear ℝ (A : Set ℂ) := by
  obtain ⟨N,hN⟩ := bounded_dense D k J hd hj
  refine ⟨N,?_⟩
  intro P hn hm hp X hs hx
  have hf : ¬LineBound X k := fun hb => hp (hN P hn hm X hs hb hx)
  unfold LineBound at hf
  push Not at hf
  obtain ⟨Y,hY,hc,hy⟩ := hf
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hy.le
  exact ⟨A,hA.trans hY,ha,hc.subset (coe_subset.mpr hA)⟩

end Directions.BandGap.Lift
