/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.CapMarksFree

/-!
# A uniform tail estimate without any bound on collinearities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.CapMarks


open Complex Grid Corners Views Views.Spread Observers Wiring Wiring.Sectors
variable {P X : Finset ℂ} {k t A C : ℕ}

theorem gp_heavy (ht : 36*P.card ≤ t^2) (k : ℕ)
    (hm : ∀ X, Full P X → General X → A*X.card ≤ P.card) :
    A * gpScore P k t ≤ 2*P.card^2 := by
  have hh (X) (h : X ∈ gpBright P k t) :
      A*(marks P X k).card^2 ≤ P.card*X.card := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (marks_sub P X k)) 2))
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hm X (mem_gpBright.mp h).1 (mem_gpBright.mp h).2.1)
  rw [gpScore,mul_sum]
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  have hl := gp_incidence ht k
  unfold totalHits at hl
  linarith only [Nat.mul_le_mul_left P.card hl,Nat.zero_le (P.card^2)]

theorem gp_score_tail (hs : Set.InjOn re ↑P) (hk : 0 < k)
    (hm : ∀ X, Full P X → General X → A*X.card ≤ P.card) (ht : 0 < t) :
    t*A*gpScore P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 := by
  suffices ∀ i t : ℕ, P.card+1 ≤ t+i → 0 < t →
      t*A*gpScore P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 from
    this (P.card+1) t (by omega) ht
  intro i
  induction i with
  | zero =>
    intro t ht _
    have he : gpBright P k t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hf,_,hh⟩ := mem_gpBright.mp hX
      have := hh.trans ((picked_le P X k).trans (card_le_card hf.sub))
      omega
    simp [gpScore,he]
  | succ i ih =>
    intro t hn ht
    by_cases ha : 36*P.card ≤ t^2
    · have hs := gp_heavy ha k hm
      linarith only [Nat.mul_le_mul_left t hs,Nat.zero_le (A*toll k*P.card^2)]
    have hh := ih (2*t) (by omega) (by omega)
    have hcount := counted (κ:=k) (U:=gpBright P k t) hs ht (by omega)
      (fun _ h => (mem_gpBright.mp h).1) (fun _ h => (mem_gpBright.mp h).2.1)
      (fun _ h => (mem_gpBright.mp h).2.2)
    have hc := Nat.mul_le_mul_left (2*t*A) (gp_split P hk t)
    unfold toll at hh ⊢
    linarith only [hh,hc,Nat.mul_le_mul_left (32*A*k^2) hcount]

theorem gp_small (hs : Set.InjOn re ↑P) (hn : 0 < P.card) (hk : 0 < k) (ht : 0 < t)
    (ha : 4*C*toll k ≤ t) (hm : ∀ X, Full P X → General X → 4*C*X.card ≤ P.card) :
    C*(gpTagged P k t).card < P.card^2 := by
  by_contra! hc
  have htail := gp_score_tail hs hk hm ht
  have hd := hc.trans (Nat.mul_le_mul_left C (gpTagged_le P k t))
  linarith only [htail,Nat.mul_le_mul_left (4*t) hd,Nat.mul_le_mul_right (P.card^2) ha,
    Nat.mul_pos ht (Nat.pow_pos (n:=2) hn)]

end Directions.BandGap.Lift.CapMarks
