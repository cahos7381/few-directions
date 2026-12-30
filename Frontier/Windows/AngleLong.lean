/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleStrings

/-!
# Transferred sightings supported by long collinear strings
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {Q : Finset ℂ} {J : ℕ}

theorem line_test_size (hc : Rank.Projection.Clean P) (hb : LineBound P B) (hk : 0 < K)
    (L : ℕ) : K^2*(lineTest K L P).card ≤ 2*L*(9*K*B*P.card+1152*P.card^2) := by
  rw [sq,mul_assoc]
  apply (Nat.mul_le_mul_left _ (paths_many P K L)).trans
  apply (Nat.mul_le_mul_left _ (paths_few hc K L)).trans
  rw [mul_left_comm K]
  exact Nat.mul_le_mul_left _ (Rich.richPairs_size hb hk)

def feeLine (C L : ℕ) := 2*L*(9*C+1152*C^2)

theorem line_test_bound (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hk : 0 < K) (hs : K*B ≤ S) (hh : J*q*feeLine C L ≤ K) :
    Test.Bound (lineTest K L) P S C ((J*K)*q) := by
  intro Q hq hn
  have hc' : Rank.Projection.Clean Q := ⟨fun _ h _ h' => hc.sep (hq h) (hq h')⟩
  have h : K^2*(lineTest K L Q).card ≤ feeLine C L*S^2 := by
    apply (line_test_size hc' (hb.mono hq) hk L).trans
    calc
      _ ≤ 2*L*(9*S*(C*S)+1152*(C*S)^2) := by rw [mul_assoc 9];gcongr
      _ = _ := by unfold feeLine;ring
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = J*q*(K^2*(lineTest K L Q).card) := by ring
    _ ≤ J*q*(feeLine C L*S^2) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hh

/-- No exact ratio is required along the line. The local exchange
window may grow linearly in the requested length of the string. -/
theorem line_transfer (q D J L : ℕ) :
    ∃ K₀ : ℕ, ∀ {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {B S T K : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      K₀ ≤ K → K*B ≤ S → 0 < S → S ≤ P.card → S ≤ J*K*T →
      E ⊆ P.offDiag → Pass (lineTest K L) P S T E → q*E.card < P.card^2 := by
  obtain ⟨C,W,h⟩ := transfer_flex q D
  refine ⟨18*(4*(q+1))+J*W*feeLine C L+1,?_⟩
  intro P E B S T K hc hb hd hk hs hs' hn hj he hg
  have h' : 18*(4*(q+1))*B ≤ P.card :=
    (Nat.mul_le_mul_right _ (show 18*(4*(q+1)) ≤ K by omega)).trans (hs.trans hn)
  exact h hc hb hd h' hs' hn hj he hg (line_test_bound hc hb (by omega) hs (by omega))

theorem ratio_flex (q D J : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {B S T : ℕ} {α : ℝ},
      α ≠ 0 → α ≠ 1 →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      (B+1)^M < S → S ≤ P.card → S ≤ J*T →
      E ⊆ P.offDiag → Pass (ratioTest α) P S T E → q*E.card < P.card^2 := by
  obtain ⟨C,W,h⟩ := transfer_flex q D
  let H := 18*(4*(q+1))
  let A := ratioPower (J*W) C+1
  refine ⟨(J*W+H)+A,?_⟩
  intro P E B S T α ha hb hc hl hd ht hs hj he hg
  have hB := positive_bound hl (show 0 < P.card by omega)
  have hw : (J*W+H)*(B+1)^A < S := by
    rw [pow_add] at ht
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le) ht
  have hn : H*B ≤ P.card := by
    apply le_trans _ (hw.le.trans hs)
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have hk : (J*W)*(B+1)^ratioPower (J*W) C < S :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) hw
  exact h hc hl hd hn (by omega) hs hj he hg (ratio_bound ha hb hl hk)

end Directions.BandGap.Lift.Angles
