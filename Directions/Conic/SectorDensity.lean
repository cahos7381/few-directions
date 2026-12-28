module

public import Directions.Conic.SectorHeavy

/-!
# Coverage of point pairs by full conic intersections
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B X : Finset ℂ} {i j r u D N : ℕ} {x y : ℂ}

theorem measured (hp : Regular P) {M : ℕ} (hr : 0 < r) (hd : 0 < D)
    (hm : (lines P).card ≤ M*(D*r))
    (hu : factor D * u ≤ 2*r) (hn : linearLimit 6 4 (budget D) < 6*r)
    (hL : D*r ≤ N*u) :
    (pairs P).card ≤ (M*((P.card+P.card)*(3*r-1))+(turns P).card*(D*r)) +
      N * Wiring.pairs P u := by
  have hs : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  have h := clean_sum hp (Nat.mul_pos hd hr) (hs.trans hm)
  have ht (b : ℕ) (_ : b ∈ range M) :
      (clean P (b*(D*r)) ((b+1)*(D*r))).card ≤
        (P.card+P.card)*(3*r-1) + N*(hit P u (b*(D*r)) ((b+1)*(D*r))).card := by
    rw [Nat.add_mul,one_mul]
    exact clean_to_hit hp _ hr hu hn hL
  have h' := sum_le_sum ht
  rw [sum_add_distrib,sum_const_nat (m := (P.card+P.card)*(3*r-1)) (fun _ _ => rfl),
    card_range,← mul_sum] at h'
  have hh : (∑ b ∈ range M, (hit P u (b*(D*r)) ((b+1)*(D*r))).card) ≤ Wiring.pairs P u :=
    (hit_sum ..).trans (cover_square ..)
  linarith only [h,h',Nat.mul_le_mul_left N hh]

def loadFactor := 96*factor 96

theorem price {n T : ℕ} (hr : 0 < r) (hn : 96*r ≤ n)
    (ht : 768*T*r ≤ n*n) :
    ∃ M : ℕ, 2*n ≤ M*(96*r) ∧
      8*(M*((n+n)*(3*r-1))+T*(96*r)) + 4*n ≤ 3*n*n := by
  let M := n/(48*r)+1
  have hu : n < M*(48*r) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 48*r)).mp
    (Nat.lt_succ_self _)
  have hb : M*(48*r) ≤ n+48*r := by
    unfold M
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨M,by linarith only [hu],?_⟩
  have h₀ : 32*(M*r) ≤ n := by linarith only [hb,hn]
  have h₁ := Nat.mul_le_mul_left n h₀
  have h₂ := Nat.mul_le_mul_left (M*(n+n)) (Nat.sub_le (3*r) 1)
  have h₃ : 8*n ≤ n*n := Nat.mul_le_mul_right n (show 8 ≤ n by omega)
  linarith only [h₁,h₂,h₃,ht]

theorem many_squares (hp : Regular P) (hu : 0 < u)
    (hs : loadFactor*u ≤ P.card) (hm : (lines P).card ≤ 2*P.card)
    (hn : linearLimit 6 4 (budget 96) < 6*(factor 96*u))
    (hk : 768*(turns P).card*(factor 96*u) ≤ P.card*P.card) :
    P.card^2 ≤ 8*loadFactor*Wiring.pairs P u := by
  let r := factor 96*u
  have hr : 0 < r := by unfold r factor budget;positivity
  have hL : 96*r = loadFactor*u := by unfold loadFactor r;ring
  obtain ⟨M,hM,hb⟩ := price hr (hL.le.trans hs) hk
  have h₁ := measured hp hr (by decide : 0 < 96) (hm.trans hM)
    (show factor 96*u ≤ 2*r by unfold r;omega) hn hL.le
  have h₂ := pair_count hp
  have h₃ : P.card*P.card ≤ 2*(pairs P).card + P.card := by omega
  linarith only [h₁,h₃,hb]

/-- The upper bound is adjustable by the same scale D as in the
large-family estimate. Only the final error term changes. -/
theorem scaled_tail (hp : Regular P) (h : Adequate 9 1 5 32768 P.card r)
    (hm : ∀ X, Full P X → 3*D*X.card ≤ 2*P.card) (hu : r ≤ u) :
    16*u*D*Wiring.pairs P u ≤ 12*u*P.card^2 + D*r*P.card^2 := by
  suffices ∀ a u : ℕ, P.card+1 ≤ u+a → r ≤ u →
      16*u*D*Wiring.pairs P u ≤ 12*u*P.card^2 + D*r*P.card^2 from
    this (P.card+1) u (by omega) hu
  intro a
  induction a with
  | zero =>
    intro t ht _
    have he : family P t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hf,hh⟩ := in_family.mp hX
      have := card_le_card hf.sub
      omega
    simp [Wiring.pairs,he]
  | succ a ih =>
    intro t ht hu
    by_cases ha : 36*P.card ≤ t^2
    · have hs := Local.scaled_large hp.gen ha hm
      linarith only [Nat.mul_le_mul_left t hs,Nat.zero_le (D*r*P.card^2)]
    have h₀ := h.positive Views.Rich.ordinary_input
    have hh := ih (2*t) (by omega) (by omega)
    have hb := medium hp Views.Rich.ordinary_input h hu (by omega)
    have hc := Nat.mul_le_mul_left (32*t*D) (separate_levels P t)
    linarith only [hh,Nat.mul_le_mul_left D hb,hc]

def mult := 16*loadFactor

theorem large_curve (hp : Regular P) (h : Adequate 9 1 5 32768 P.card r)
    (hs : loadFactor*(mult*r) ≤ P.card) (hm : (lines P).card ≤ 2*P.card)
    (hn : linearLimit 6 4 (budget 96) < 6*(factor 96*(mult*r)))
    (hk : 768*(turns P).card*(factor 96*(mult*r)) ≤ P.card*P.card) :
    ∃ X, Full P X ∧ 2*P.card < 3*mult*X.card := by
  have hr := h.positive Views.Rich.ordinary_input
  have hw : 0 < loadFactor := by unfold loadFactor factor budget;positivity
  have hd : 0 < mult := Nat.mul_pos (by decide) hw
  have hu : 0 < mult*r := Nat.mul_pos hd hr
  have h₀ := (Nat.mul_pos hw hu).trans_le hs
  have he := many_squares hp hu hs hm hn hk
  by_contra! hsmall
  have ht := scaled_tail hp h hsmall (Nat.le_mul_of_pos_left r hd)
  have hu' : 16*mult*Wiring.pairs P (mult*r) ≤ 13*P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hu
    linarith only [ht]
  rw [mult] at hu' he
  linarith only [hu',he,Nat.pow_pos (n := 2) h₀]

end Directions.Wiring.Sectors
