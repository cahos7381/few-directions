/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.SieveCount
public import Power31.Box.SieveGain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! On arbitrarily large boxes the unoriented ratio is strictly below its primitive-vector limit. -/

open Literal
variable {d m n : ℕ}

theorem visible_bound (d m n : ℕ) :
    (∑ j ∈ range n, ((visible d (m/(j+1))).card:ℝ)) ≤ (2*(m:ℝ)+1)^d := by
  exact_mod_cast visible_sum d m n

theorem small_visible (hd : 2 ≤ d) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ boxZeta d * (visible d m).card < (2:ℝ)^d * ((m:ℝ)+1)^d := by
  obtain ⟨n,hn,hg⟩ := gain hd (Nat.succ_pos M)
  let m := (M+1)*n
  by_contra! hs
  have hh (j : ℕ) (hj : j ∈ range n) : M ≤ m/(j+1) := by
    have hj' : j+1 ≤ n := mem_range.mp hj
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      (Nat.mul_le_mul (Nat.le_succ M) hj')
  apply hg.not_ge
  calc
    (2:ℝ)^d * divisorMass d m n ≤
        boxZeta d * (∑ j ∈ range n, ((visible d (m/(j+1))).card:ℝ)) := by
      unfold divisorMass
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun j hj => hs _ (hh _ hj)
    _ ≤ _ := mul_le_mul_of_nonneg_left (visible_bound d m n) (boxZeta_pos hd).le

theorem small_directions (hd : 2 ≤ d) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ ∀ (u : Param d) (S : Finset (Point d (m+1))),
      ((slopes (S.image (project u))).card:ℝ) <
        (2:ℝ)^(d-1)/boxZeta d * ((m:ℝ)+1)^d := by
  obtain ⟨m,hm,hg⟩ := small_visible hd M
  refine ⟨m,hm,fun u S => ?_⟩
  have hh : 2*((slopes (S.image (project u))).card:ℝ) ≤ (visible d m).card :=
    by exact_mod_cast count_visible u m S
  have h := (mul_le_mul_of_nonneg_left hh (boxZeta_pos hd).le).trans_lt hg
  rw [div_mul_eq_mul_div,lt_div_iff₀ (boxZeta_pos hd)]
  rw [show (2:ℝ)^d = 2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at h
  linarith only [h]

end Directions.BandGap.Lift.Box
