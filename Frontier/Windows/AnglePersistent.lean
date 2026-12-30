/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleWeight

/-!
# At a polynomial rank tolerance fixed ratios must separate rapidly
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

/-- One residence-time estimate works for all genuine physical labels, including
zero angular distance. There is no summation over dyadic distances. -/
theorem persistent_sparse (q D C : ℕ) :
    ∃ M F : ℕ, ∀ {P : Finset ℂ} {B S : ℕ} {α : ℝ}, α ≠ 0 → α ≠ 1 →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      F*(B+1)^M < S → S ≤ P.card → q*(persistent P S C α).card < P.card^2 := by
  let a := 2*(q+1)
  let K := 2304*a
  let W := a*(2*K*C)*(2*D)
  refine ⟨triplePower W+1,W+18*a,?_⟩
  intro P B S α ha hb hc hl hd ht hs
  have hn : 0 < S := by omega
  have h₁ : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hs)
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have h₂ : W*(B+1)^triplePower W < S := by
    apply lt_of_le_of_lt _ ht
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hr := rich_charge (show 0 < a by unfold a;omega) hl h₁
  have hv := visits_count hc ha hb hl hd h₂ hs
  have hv' : a * (2*K*C * ∑ e ∈ Rich.triples P α, visits P S α e) ≤ P.card^2*S := by
    by_cases h : D = 0
    · have h' : (lines P).card = 0 := by rw [h,zero_mul] at hd;omega
      simp [visits,h']
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
    calc
      _ = W * ∑ e ∈ Rich.triples P α, visits P S α e := by unfold W;ring
      _ ≤ 2*D*P.card^2*S := hv
      _ = _ := by rw [mul_assoc]
  have hh := Nat.mul_le_mul_left a (payment hc hn C K α)
  rw [mul_add] at hh
  have he : a*(persistent P S C α).card ≤ 2*P.card^2 := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc a]
    apply hh.trans
    rw [←mul_assoc a,two_mul (P.card^2),add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hr) hv'
  unfold a at he
  rw [mul_assoc,add_mul,one_mul] at he
  by_cases hf : (persistent P S C α).card = 0
  · rw [hf,mul_zero];exact pow_pos (hn.trans_le hs) _
  omega

theorem persistent_power (q D C : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B S : ℕ} {α : ℝ}, α ≠ 0 → α ≠ 1 →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      (B+1)^M < S → S ≤ P.card → q*(persistent P S C α).card < P.card^2 := by
  obtain ⟨M,F,h⟩ := persistent_sparse q D C
  refine ⟨F+M,?_⟩
  intro P B S α ha hb hc hl hd ht hs
  have hB := positive_bound hl (show 0 < P.card by omega)
  apply h ha hb hc hl hd _ hs
  rw [pow_add] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le) ht

end Directions.BandGap.Lift.Angles
