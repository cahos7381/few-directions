/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.LineSpectrum
public import Power31.DenseLines
public import Directions.Reduction.UngarDirection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-- The least possible direction count with a prescribed longest line is
floor(b/2) times n up to a bounded additive term. This consequence alone
already follows from the fixed-cap theorem of the earlier paper. -/
theorem fixed_lower (b : ℕ) (hb : 2 ≤ b) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → MaximumLine P b →
    b/2*P.card + 7*(b/2-1) ≤ (slopes P).card + 30*(b/2-1)^2 + 1 := by
  let D := b/2-1
  by_cases hd : D = 0
  · refine ⟨b+1,?_⟩
    intro P hn h
    have ht : ¬Collinear ℝ (P : Set ℂ) := fun hc =>
      (show b < P.card by omega).not_ge (h.1 P (Subset.refl _) hc)
    have hl := Ungar.direction ht
    rw [card_slopes,card_lines,show b/2=1 by unfold D at hd;omega]
    omega
  have hj : b/2 = D+1 := by unfold D;omega
  obtain ⟨M,hM⟩ := bounded_chief (D+1) b (by omega)
  refine ⟨M+9000000*(D+1)^7,?_⟩
  intro P hn h
  change b/2*P.card + 7*D ≤ (slopes P).card + 30*D^2 + 1
  rw [card_slopes,hj]
  by_contra! hm
  have hD : D ≤ D^2 := Nat.le_self_pow (by decide) _
  obtain ⟨F,f,A,g⟩ := (hM P h.1 (by omega) (by omega)).principal_gap
    (D:=D) (by omega) (by omega) hm
  have hL := (trace_of_normal (by omega : 1 ≤ D) g).lines (by omega)
  obtain ⟨X,hx,hX,hc⟩ := h.2
  have := hL X hx hX
  omega

/-- A version without a minimum operator. The upper example works at each size. -/
theorem fixed_cost (b : ℕ) (hb : 2 ≤ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ P : Finset ℂ, P.card = n ∧ MaximumLine P b ∧ (slopes P).card ≤ b/2*n) ∧
      (∀ P : Finset ℂ, P.card = n → MaximumLine P b →
        b/2*n + 7*(b/2-1) ≤ (slopes P).card + 30*(b/2-1)^2 + 1) := by
  obtain ⟨M,hM⟩ := fixed_lower b hb
  refine ⟨M+b+2,?_⟩
  intro n hn
  obtain ⟨P,hP,hm,h⟩ := small_example (n:=n) hb (by omega)
  refine ⟨⟨P,hP,h,hm⟩,?_⟩
  rintro Q rfl g
  exact hM Q (by omega) g

theorem below_one {C : ℝ} (hc : C < 1) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card → Collinear ℝ (P : Set ℂ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(1-C))
  refine ⟨N,?_⟩
  intro P hn hm
  by_contra he
  have hu := Ungar.direction he
  have ht := (div_lt_iff₀ (show (0:ℝ) < 1-C by linarith)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  rw [card_slopes,card_lines] at hm
  have h' : (P.card:ℝ) ≤ (codes P).card + (1:ℝ) := by
    exact_mod_cast (show P.card ≤ (codes P).card+1 by omega)
  linarith

end Directions.BandGap.Lift.Power
