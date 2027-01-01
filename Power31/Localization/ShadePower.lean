/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeGrid

/-!
# Persistent rank packets with only a global linear-scale trace cutoff
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}

theorem low_doubles (q D H : ℕ) :
    ∃ F G N, 0 < F ∧ 0 < G ∧ ∀ {P : Finset ℂ} {B S L M : ℕ} {up : Bool},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      S*S ≤ P.card → F*(B+1)^G < S → SmallTraces P P.card N →
      F*(loss L M+2*H) < S → q*(doubles P S L M H up).card < P.card^2 := by
  let a := 6*(q+1)
  let K := 2304*a
  let C := a*K
  let d := 2*(D+1)+1
  obtain ⟨R,G,N,hR,hG,h⟩ := shade_grid (a*d) C H
  let F := a*(K*(D+1)) + R + 18*a
  refine ⟨F,G,N,by unfold F;omega,hG,?_⟩
  intro P B S L M up hc hb hd hn ht hg hf
  have hs : 0 < S := by omega
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have h₁ : R*(B+1)^G < S :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show R ≤ F by unfold F;omega)) ht
  have h₂ : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hn')
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow hG.ne' _))
  have h₃ : a*(K*(D+1))*(loss L M+2*H) ≤ S :=
    (Nat.mul_le_mul_right _ (show a*(K*(D+1)) ≤ F by unfold F;omega)).trans hf.le
  have hgrid (E : Finset (ℂ × ℂ)) (he : ∀ e ∈ E, Good P S K C L M H up e) :
      a*E.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;positivity)
    rw [←mul_assoc,mul_comm d a]
    exact h hc hb hd h₁ hg hn' he
  have hh := costs (show 0 < a by unfold a;omega) hc hb hd hs hn rfl rfl h₂ h₃ hgrid
  have hn'' : 0 < P.card^2 := pow_pos (hs.trans_le hn') 2
  unfold a at hh
  rw [mul_assoc,add_mul,one_mul] at hh
  by_cases he : (doubles P S L M H up).card = 0
  · rw [he,mul_zero];exact hn''
  omega

theorem low_packets (q D H : ℕ) :
    ∃ F G N, 0 < F ∧ 0 < G ∧ ∀ {P : Finset ℂ} {S L R B : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      S*S ≤ P.card → S*S ≤ R → F*(B+1)^G < S → SmallTraces P P.card N →
      F*(loss L P.card + 2*(2*H)) < S → q*(packets P L H R).card < P.card^2 := by
  let a := 3*(q+1)
  let K := 2304*a
  let W := a*(K*(2*H+1))
  obtain ⟨f,G,N,hf₀,hG,h⟩ := low_doubles (2*W) D (2*H)
  let F := a*(K*(D+1)) + f + 18*a
  have ha : 0 < a := by unfold a;omega
  have hF : f ≤ F := by unfold F;omega
  refine ⟨F,G,N,by omega,hG,?_⟩
  intro P S L R B hc hb hd hn hr ht hg hf
  have hs : 0 < S := by omega
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have hb' : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hn')
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow hG.ne' _))
  have h₁ : a*(K*(D+1))*(2*H) ≤ S :=
    (Nat.mul_le_mul (show a*(K*(D+1)) ≤ F by unfold F;omega)
      (show 2*H ≤ loss L P.card + 2*(2*H) by omega)).trans hf.le
  have hdbl (up) := h (up:=up) hc hb hd hn
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hF) ht) hg
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hF) hf)
  have h₃ : W*(records P S L H).card ≤ P.card^2 := by
    have hp := hdbl true
    have hm := hdbl false
    apply le_trans (Nat.mul_le_mul_left W (card_union_le ..))
    rw [mul_add]
    rw [mul_assoc] at hp hm
    omega
  have h₄ := packet_cost ha hc hb hd hs hn' hr rfl hb' h₁ h₃
  have hn'' : 0 < P.card^2 := pow_pos (hs.trans_le hn') 2
  unfold a at h₄
  rw [mul_assoc,add_mul,one_mul] at h₄
  by_cases he : (packets P L H R).card = 0
  · rw [he,mul_zero];exact hn''
  omega


/-- Positive density of polynomially separated six-wire packets forces
a line of polynomial size or a general-position conic of linear size. -/
theorem remote (q D H k : ℕ) (hk : 0 < k) :
    ∃ J C, ∀ {P : Finset ℂ} {B R L : ℕ},
      Rank.Projection.Clean P → LineBound P B → SmallTraces P P.card C →
      (lines P).card ≤ D*P.card → P.card ≤ R^k →
      (L+1)^(8*k) ≤ P.card → (B+1)^J < P.card →
      q*(packets P L H R).card < P.card^2 := by
  obtain ⟨F,G,C,_,_,h⟩ := low_packets q D H
  obtain ⟨N,hN⟩ := reserve_growth F H k
  refine ⟨max N ((F+G)*(2*k)),C,?_⟩
  intro P B R L hc hb hg hd hr hL hn
  have hn₀ : 0 < P.card := by omega
  have hb' := positive_bound hb hn₀
  have hn' : N ≤ P.card :=
    ((Nat.lt_pow_self (n:=N) (show 1 < B+1 by omega)).le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left ..))).trans hn.le
  let S := max ((B+1)^(F+G)) (reserve F H L P.card)
  have hS : S^(2*k) ≤ P.card := by
    unfold S
    rcases max_choice ((B+1)^(F+G)) (reserve F H L P.card) with ht|ht
    · rw [ht,←pow_mul]
      exact (Nat.pow_le_pow_right (by omega) (le_max_right ..)).trans hn.le
    rw [ht]
    exact hN _ _ hn' hL
  rw [pow_mul,sq] at hS
  have ht : F*(B+1)^G < S := by
    apply lt_of_lt_of_le _ (le_max_left ..)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (by positivity)
  exact h hc hb hd ((Nat.le_pow hk).trans hS)
    ((Nat.pow_le_pow_iff_left hk.ne').mp (hS.trans hr)) ht hg
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))


end Directions.BandGap.Lift.Shelves
