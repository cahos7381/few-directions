/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellHeight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

theorem divisor_small (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m ≤ N^128, m.divisors.card^k ≤ N := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (smallDivisors (k*128))
  filter_upwards [eventually_ge_atTop (T^k)] with N hN m hm
  rcases le_or_gt T m with ht|ht
  · apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [← pow_mul]
    exact (hT _ ht).trans hm
  exact (Nat.pow_le_pow_left ((Nat.card_divisors_le_self m).trans ht.le) k).trans hN

set_option exponentiation.threshold 512 in
theorem bands_small {k : ℕ} (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, (bands (N^128)).card^k ≤ N := by
  let L := 2*(k*257)
  have hl : 0 < L := by unfold L; omega
  let T := L*(2*L+4)
  filter_upwards [eventually_ge_atTop (2^T),eventually_ge_atTop 2] with N hn hN
  let y := (N^128)^2+1
  let j := Nat.log 2 y
  have hj : T ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (hn.trans (le_trans ((Nat.le_self_pow (by decide : 128 ≠ 0) N).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)) (Nat.le_succ _)))
  have hp : 1 ≤ T := Nat.mul_pos hl (Nat.succ_pos _)
  have hi : 1 ≤ j := hp.trans hj
  have hh : 2*(j+1) ≤ (j+1)^2 := by nlinarith
  have hy : y ≤ N^257 := by
    unfold y
    rw [← pow_mul, show 128*2 = 256 by decide,pow_succ N 256]
    have h₀ := Nat.one_le_pow 256 N (by omega)
    exact le_trans (by omega : N^256+1 ≤ N^256*2) (Nat.mul_le_mul_left _ hN)
  apply (Nat.pow_le_pow_iff_left (by decide : 257 ≠ 0)).mp
  rw [← pow_mul,card_bands]
  refine (Nat.pow_le_pow_left hh (k*257)).trans ?_
  rw [← pow_mul]
  exact (DivisorEstimate.powers hl hj).trans
    ((Nat.pow_log_le_self 2 (show y ≠ 0 by unfold y; exact Nat.succ_ne_zero _)).trans hy)

/-- A uniform subpower count for every nonsingular integral affine conic
of polynomial height and nonzero quadratic discriminant. -/
theorem uniform {k : ℕ} (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ F : Form ℤ, F.bounded (N^16) → F.disc ≠ 0 →
      F.delta ≠ 0 → ∀ S : Points, Inside N S → Lies F S → S.card^k ≤ N := by
  filter_upwards [eventually_ge_atTop 2,divisor_small (2*k*2),
    bands_small (k:=2*k*2) (by omega)] with N hn hm hb F h hs hd S hi he
  obtain ⟨t,ht,ht'⟩ := choose_lead hd
  have h₁ : t.natAbs ≤ 1 := by rw [← Int.natCast_natAbs] at ht; omega
  obtain ⟨e,D,hδ,hD,he',hR⟩ := squarefree_part hd
  have htgt : target F t ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ht') hs
  have hh := (family_of h hn hd ht' h₁ hi he hδ he' hR).bound hD htgt
  have ha := hm (target F t).natAbs ((Height.norm h h₁).trans (height64 hn))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left hh (k*2)).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc 2 k 2,sq N]
  exact Nat.mul_le_mul ha hb

end Pell

theorem nonParabolic : NonParabolic := Pell.uniform (k:=3) (by decide)

end Directions.Grid
