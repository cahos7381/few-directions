/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleSparse

/-!
# Distant labels force a line of polynomial size
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

open Filter

theorem log_growth (C K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C*depth n^K < n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt K
    (by norm_num : (1:ℝ) < 2)).const_mul (2*C:ℝ)
  rw [mul_zero] at h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨2^M,fun n hn => ?_⟩
  have hn' : 0 < n := (pow_pos (by decide : 0 < 2) M).trans_le hn
  have hm : M ≤ depth n :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have he : (2*C:ℝ)*((depth n:ℝ)^K/2^depth n) < 1 := hM _ hm
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at he
  have he' : 2*C*depth n^K < 2^depth n := by exact_mod_cast he
  rw [depth,pow_succ,mul_assoc] at he'
  unfold depth
  have hp := Nat.pow_log_le_self 2 hn'.ne'
  omega

theorem waste_growth (F L K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (F*(waste n+2*L)+1)^K < n := by
  let A := F*(18+2*L)+1
  obtain ⟨N,hN⟩ := log_growth (A^K) (2*K)
  refine ⟨N,fun n hn => ?_⟩
  have h : 1 ≤ depth n^2 := Nat.one_le_pow _ _ (by unfold depth;omega)
  have he : F*(waste n+2*L)+1 ≤ A*depth n^2 := by
    calc
      F*(waste n+2*L)+1 = F*(18*depth n^2+2*L*1)+1 := by unfold waste;ring
      _ ≤ F*(18*depth n^2+2*L*depth n^2)+depth n^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ h) _)) h
      _ = _ := by unfold A;ring
  apply lt_of_le_of_lt (Nat.pow_le_pow_left he _)
  rw [mul_pow,←pow_mul]
  exact hN n hn

theorem positive_bound (hb : LineBound P B) (hn : 0 < P.card) : 0 < B := by
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have h := hb.by_diff (singleton_subset_iff.mpr hx) (p:=x) (v:=0)
    (fun y hy => ⟨0,by rw [mem_singleton.mp hy,sub_self,zero_smul]⟩)
  rw [card_singleton] at h
  exact h

/-- If a positive fraction of edges are witnessed at polynomial distance in the
physical order of slopes, a positive power of the points lie on one line. -/
theorem power (q D L k : ℕ) (hk : 0 < k) :
    ∃ H : ℕ, ∀ {P : Finset ℂ} {B R : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      P.card ≤ R^k → (B+1)^H < P.card →
      q*(witnesses P L R).card < P.card^2 := by
  obtain ⟨M,F,h⟩ := sparse q D L
  obtain ⟨N,hN⟩ := waste_growth F L (2*k)
  refine ⟨max N ((F+M)*(2*k)),?_⟩
  intro P B R hc hb hd hr hn
  have hn₀ : 0 < P.card := by omega
  have hb' := positive_bound hb hn₀
  have hn' : N ≤ P.card :=
    ((Nat.lt_pow_self (n:=N) (show 1 < B+1 by omega)).le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left ..))).trans hn.le
  let S := max ((B+1)^(F+M)) (F*(waste P.card+2*L)+1)
  have hS : S^(2*k) ≤ P.card := by
    unfold S
    rcases max_choice ((B+1)^(F+M)) (F*(waste P.card+2*L)+1) with ht|ht
    · rw [ht,←pow_mul]
      exact (Nat.pow_le_pow_right (by omega) (le_max_right ..)).trans hn.le
    rw [ht]
    exact (hN P.card hn').le
  rw [pow_mul,sq] at hS
  apply h hc hb hd (S:=S) ((Nat.pow_le_pow_iff_left hk.ne').mp (hS.trans hr))
    ((Nat.le_pow hk).trans hS)
  · apply lt_of_lt_of_le _ (le_max_left ..)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (by positivity)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)

end Directions.BandGap.Lift.Angles
