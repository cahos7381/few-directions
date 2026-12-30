module

public import Addenda.Asymptotics.SlopeSum29Ellipse

/-!
# Growth on a large ellipse

The two-sample bound alone treats sets with a positive proportion of points
on an ellipse, with no bound on the other points or their directions.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

variable {P W : Finset ℂ} {S T : Finset ℝ} {K J s : ℕ} {c : ℝ}

def cost (J K : ℕ) := K*K*(K*K)*((128*J*K*8)*(128*J*K*8))*2

theorem price (hK : 0 < K) (hJ : 0 < J) (hs : 8 ≤ s)
    (hm : P.card ≤ 128*J*s) (hn : 0 < P.card)
    (ht : P.card ≤ K*T.card) (hu : (S+T).card ≤ K*P.card)
    {k : ℝ} {z : Pt} (hk : k ≠ 0) (hw : Hits (branch k z) S S (32*s)) :
    s ≤ cost J K := by
  have he : (S+T).card ≤ 128*J*K*s := hu.trans ((Nat.mul_le_mul_left K hm).trans
    (by apply le_of_eq; ring))
  have hv : (S+T).card ≤ K*K*T.card := by
    rw [Nat.mul_assoc]
    exact hu.trans (Nat.mul_le_mul_left _ ht)
  have h₁ := hyper_grid hk z hs (by positivity) he hw
  have h₂ := Nat.mul_le_mul hv hv
  have h₃ : 0 < T.card := by
    by_contra! h
    rw [show T.card = 0 by omega,Nat.mul_zero] at ht
    omega
  apply Nat.le_of_mul_le_mul_left (c:=T.card*T.card) _ (by positivity)
  unfold cost
  refine h₁.trans ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h₂)).trans ?_)
  apply le_of_eq
  ring

theorem ellipse_more (hK : 0 < K) (hJ : 0 < J)
    (hp : Wiring.Regular P) (hw : W ⊆ P) (he : OnEllipse W)
    (hn : 64*J*(cost J K+8) ≤ P.card) (hm : P.card ≤ J*W.card)
    (T : Finset ℝ) (ht : P.card ≤ K*T.card) :
    K*P.card < (slopeSet P+T).card := by
  have hn' : 64*(cost J K+8) ≤ W.card := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      _ = 64*J*(cost J K+8) := by ring
      _ ≤ _ := hn.trans hm
  let s := W.card / 64
  have hs : cost J K+8 ≤ s := by unfold s; omega
  have h₁ : P.card ≤ 128*J*s := hm.trans (by
    rw [mul_comm 128, mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold s; omega))
  obtain ⟨k,z,hk,U,hu,hc,hd⟩ := ellipse_hits hp hw he (by omega)
  by_contra! ha
  have h₂ := price hK hJ (show 8 ≤ s by omega) h₁
    (lt_of_lt_of_le (by positivity) hn) ht ha hk (z:=z)
    ⟨U,hu,by unfold s; omega,hd⟩
  omega

theorem chief_more (hc : c < 2) (hK : 0 < K) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card → Chief P 2 →
      ∀ T : Finset ℝ, P.card ≤ K*T.card →
        K*P.card < (slopeSet P+T).card := by
  obtain ⟨N,h⟩ := exists_nat_gt (9/(2-c))
  refine ⟨N+64*2*(cost 2 K+8)+4,fun P hp hn hm h₀ T ht => ?_⟩
  obtain ⟨W,hw,he,hs,_⟩ := h₀
  have h₁ : 9/(2-c) < (P.card:ℝ) := h.trans_le (by exact_mod_cast (show N ≤ P.card by omega))
  have h₂ := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp h₁
  have h₃ : (lines P).card+9 ≤ 2*P.card := by
    exact_mod_cast (by linarith : ((lines P).card:ℝ)+9 ≤ 2*P.card)
  have h₄ : (lines W).card ≤ (lines P).card := by
    rw [card_lines,card_lines]
    exact card_le_card (codes_mono hw)
  have hel := Arithmetic.conic_ellipse (hp.gen.mono hw) he (by omega)
  exact ellipse_more hK (show 0 < 2 by decide) hp hw hel
    ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hn)) (by omega) T ht

end Directions.SlopeSum
