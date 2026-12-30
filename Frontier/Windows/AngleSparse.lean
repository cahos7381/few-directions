/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleBudget

/-!
# Few repeated-speed witnesses at a distant physical direction
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

/-- The indices are genuine slope indices, with no hypothesis on the real gaps. -/
theorem sparse (q D L : ℕ) :
    ∃ M F : ℕ, ∀ {P : Finset ℂ} {B R S : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      S*S ≤ R → S*S ≤ P.card → F*(B+1)^M < S → F*(waste P.card+2*L) < S →
      q*(witnesses P L R).card < P.card^2 := by
  let a := 6*(q+1)
  let K := 2304*a
  let C := a*K
  let d := 2*(D+1)
  obtain ⟨M,h⟩ := grid (a*d) C L
  let F := a*(K*(D+1)) + a*d + 18*a
  refine ⟨M+1,F,?_⟩
  intro P B R S hc hb hd hr hn ht hf
  have hs : 0 < S := by omega
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have h₁ : a*d*(B+1)^M < S := by
    apply lt_of_le_of_lt _ ht
    exact Nat.mul_le_mul (show a*d ≤ F by unfold F;omega)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h₂ : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hn')
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have h₃ : a*(K*(D+1))*(waste P.card+2*L) ≤ S :=
    (Nat.mul_le_mul_right _ (show a*(K*(D+1)) ≤ F by unfold F;omega)).trans hf.le
  have hgrid (E : Finset (ℂ × ℂ)) (he : ∀ e ∈ E, Regular P S K C L R e) :
      a*E.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;positivity)
    rw [←mul_assoc,mul_comm d a]
    exact h hc hb hd h₁ hn' hr he
  have hh := cost (show 0 < a by unfold a;omega) hc hb hd hs hn rfl rfl h₂ h₃ hgrid
  have hn'' : 0 < P.card^2 := pow_pos (hs.trans_le hn') 2
  unfold a at hh
  rw [mul_assoc,add_mul,one_mul] at hh
  by_cases he : (witnesses P L R).card = 0
  · rw [he,mul_zero];exact hn''
  omega

end Directions.BandGap.Lift.Angles
