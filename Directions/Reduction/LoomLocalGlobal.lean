module

public import Directions.Reduction.LoomLocalRectangle

/-!
# A bounded window of local slopes when there is no principal conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring.Sectors

open scoped Classical
open Observers Views.Spread
variable {P W : Finset ℂ} {h K : ℕ}

/-- Every full conic trace is small even measured relative to a fixed
positive-density subset of the original point set. -/
theorem local_thin (hh : 0 < h) (hk : 0 < K)
    (hp : General P) (hw : W ⊆ P) (hl : P.card ≤ h*W.card)
    (hn : 10^27*(h*K)^11*2^5 ≤ P.card)
    (hn' : 9000000*2^7 ≤ P.card) (hm : (lines P).card ≤ 2*P.card)
    (he : ¬Chief P 2) (X : Finset ℂ) (hx : Full W X) :
    K*X.card ≤ W.card := by
  by_contra! ha
  have hb : P.card < h*K*X.card := by
    rw [mul_assoc]
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_left ha hh)
  have hu : h*K ≤ 1024*(h*K)^3 := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024))
    exact Nat.le_self_pow (by decide : 3 ≠ 0) (h*K)
  exact he (principal hp (Nat.mul_pos hh hk) (by decide : 2 ≤ 2) hn hn' hm
    (hx.sub.trans hw) hx.conic (hb.trans_le (Nat.mul_le_mul_right _ hu)))

/-- The coefficient L is independent of the positive lower density 1/h. -/
theorem local_unconditional (D q : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ h : ℕ, 0 < h → ∃ N : ℕ,
    ∀ (P W A B : Finset ℂ) (i j : ℕ), Regular P → N ≤ P.card →
      (lines P).card ≤ 2*P.card → ¬Chief P 2 →
      W ⊆ P → P.card ≤ h*W.card → A ⊆ W → B ⊆ W →
      i ≤ j → j-i ≤ D*W.card →
      (∀ x ∈ A, ∀ y ∈ B, meeting W i j x y) →
      q*(A.card*B.card) < W.card^2 + q*L*((scene W i j A A).card+W.card) := by
  obtain ⟨L,K,hl,hk,hr⟩ := local_rectangle_sparse D q
  refine ⟨L,hl,?_⟩
  intro h hh
  refine ⟨max (10^27*(h*K)^11*2^5) (9000000*2^7),?_⟩
  intro P W A B i j hp hn hm he hw hd ha hb hij hnum hc
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hw' : Regular W := ⟨hp.gen.mono hw,hp.sep.mono (show (W : Set ℂ) ⊆ P from hw)⟩
  have hw₀ : 0 < W.card := by
    by_contra! hw₀
    rw [show W.card = 0 by omega,mul_zero] at hd
    omega
  exact hr W A B i j hw' ha hb hw₀ hij hnum hc
    (local_thin hh hk hp.gen hw hd hn hn' hm he)

end Wiring.Sectors

end Directions
