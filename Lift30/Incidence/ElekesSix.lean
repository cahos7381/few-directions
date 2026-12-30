/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesLinear
/-!
# Six conconic points without a general position assumption
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal

variable {P : Finset ℂ} {D J : ℕ}

theorem conic_subset {A : Finset ℂ} (ha : A ⊆ P) (he : OnConic P) : OnConic A := by
  obtain ⟨a,b,c,d,e,f,h,h'⟩ := he
  exact ⟨a,b,c,d,e,f,h,fun z hz => h' z (ha hz)⟩

theorem LinearChief.six (h : LinearChief) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ∃ A ⊆ P, A.card = 6 ∧ OnConic A := by
  obtain ⟨N,hN⟩ := h.packing hd (show 0 < 2 by decide)
  refine ⟨N+2*D+6,?_⟩
  intro P hn hm
  rcases hN P (by omega) hm with ⟨X,hX,_,he,hx,_⟩|⟨T,⟨hT,hdis⟩,ht⟩
  · obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show 6 ≤ X.card by omega)
    exact ⟨A,hA.trans hX,ha,conic_subset hA he⟩
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  exact ⟨A ∪ B,union_subset (hT _ hA).1 (hT _ hB).1,
    (hT _ hA).2.six (hT _ hB).2 (hdis hA hB hne)⟩

theorem LinearChief.six_on_every_dense (h : LinearChief) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ∀ X ⊆ P, P.card ≤ J*X.card → ∃ A ⊆ X, A.card = 6 ∧ OnConic A := by
  obtain ⟨N,hN⟩ := h.six (hd.trans (Nat.le_mul_of_pos_right D hj))
  refine ⟨J*N,?_⟩
  intro P hn hm X hs hx
  apply hN X (Nat.le_of_mul_le_mul_left (hn.trans hx) hj)
  have h' : (lines X).card ≤ (lines P).card := by
    rw [card_lines,card_lines]
    exact card_le_card (codes_mono hs)
  rw [mul_assoc]
  exact h'.trans (hm.trans (Nat.mul_le_mul_left _ hx))

/-- Elekes' six-point conjecture with vertical slopes included and no general position assumption. -/
theorem LinearChief.elekes (h : LinearChief) {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ A ⊆ P, A.card = 6 ∧
        ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
          ∀ z ∈ A, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (C+2)
  have hd : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  obtain ⟨N,hN⟩ := h.six hd
  refine ⟨N,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  apply hN P hn
  exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right (show C ≤ D by linarith)
    (Nat.cast_nonneg P.card))

end Directions.BandGap.Lift

