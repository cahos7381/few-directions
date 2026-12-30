/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankCompare

/-!
# Bounding a prefix by short runs and bad starting sites
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

def Good (u f : ℕ → ℝ) (C : ℝ) (N i : ℕ) : Prop :=
  ∀ m ≥ N, u (i+m)-u i ≤ C*f m

def loss (P : ℕ → Prop) (n : ℕ) : ℕ := ((range n).filter fun i => ¬P i).card

theorem loss_run {P : ℕ → Prop} {i j : ℕ} (hi : i < j)
    (hh : ∀ k, i < k → k < j → ¬ P k) : loss P i + (j-(i+1)) ≤ loss P j := by
  let A := (range i).filter fun k => ¬P k
  let B := Ico (i+1) j
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro k hk hb
    have hk' := mem_range.mp (mem_filter.mp hk).1
    have hb' := (mem_Ico.mp hb).1
    omega
  have hs : A ∪ B ⊆ (range j).filter (fun k => ¬P k) := by
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨hk,he⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hk).trans hi),he⟩
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr hr,hh k hl hr⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,Nat.card_Ico] at hc
  exact hc

variable {u f : ℕ → ℝ} {C R L : ℝ} {N n : ℕ}

theorem Good.run (hu : Monotone u) (hc : 0 < C) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hL : C*f N ≤ L) (hn : 2 ≤ N)
    (hf : ∀ k, 0 < k → k ≤ n → f k ≤ R*k)
    {i j : ℕ} (hi : Good u f C N i) (hij : i < j) (hj : j ≤ n) :
    u j-u i ≤ L*(j-i:ℕ) + 2*C*R*(j-(i+1):ℕ) := by
  rcases lt_or_ge (j-i) N with he|he
  · have hh := (sub_le_sub (hu (show j ≤ i+N by omega)) le_rfl).trans (hi N le_rfl)
    have hm : (1:ℝ) ≤ (j-i:ℕ) := by exact_mod_cast (show 1 ≤ j-i by omega)
    exact (hh.trans hL).trans ((le_mul_of_one_le_right hl hm).trans
      (le_add_of_nonneg_right (by positivity)))
  have hh := hi (j-i) he
  rw [Nat.add_sub_of_le hij.le] at hh
  have hx := mul_le_mul_of_nonneg_left (hf (j-i) (by omega) (by omega)) hc.le
  have hw : ((j-i:ℕ):ℝ) ≤ 2*((j-(i+1):ℕ):ℝ) := by
    exact_mod_cast (show j-i ≤ 2*(j-(i+1)) by omega)
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hw (mul_nonneg hc.le hr),
    mul_nonneg hl (Nat.cast_nonneg (α:=ℝ) (j-i))]

theorem Good.prefix (h₀ : Good u f C N 0) (hu : Monotone u) (hc : 0 < C)
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hL : C*f N ≤ L) (hn : 2 ≤ N)
    (hf : ∀ k, 0 < k → k ≤ n → f k ≤ R*k) :
    u n-u 0 ≤ L*n + 2*C*R*loss (Good u f C N) n := by
  let P := Good u f C N
  have main (j : ℕ) (hj : j ≤ n) : u j-u 0 ≤ L*j + 2*C*R*loss P j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj' : j = 0
      · simp [hj',loss]
      let i := Nat.findGreatest P (j-1)
      have hi : i < j := by have := Nat.findGreatest_le (P:=P) (j-1); unfold i; omega
      have hw : P i := Nat.findGreatest_spec (Nat.zero_le _) h₀
      have hs := ih i hi (by omega)
      have ht := Good.run hu hc hr hl hL hn hf hw hi hj
      have hk : loss P i + (j-(i+1)) ≤ loss P j :=
        loss_run hi fun k hik hkj => Nat.findGreatest_is_greatest hik (by omega)
      have hk' : (loss P i : ℝ) + (j-(i+1):ℕ) ≤ loss P j := by exact_mod_cast hk
      have he : ((i:ℝ)+(j-i:ℕ)) = j := by exact_mod_cast Nat.add_sub_of_le hi.le
      linarith only [hs,ht,mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2*C*R by positivity),
        congrArg (fun a => L*a) he]
  exact main n le_rfl

end Directions.BandGap.Lift.Rank
