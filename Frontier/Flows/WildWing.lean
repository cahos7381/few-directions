/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildShots

/-!
# A crossing triangle spanning each outer gap of a long interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

variable {d : Matrix} {v : ℤ → ℝ} {n : ℕ} {i k : ℤ} {a b p q δ : ℝ}

theorem Shot.left_lt (hi : Shot d v n i a p δ) (hk : Shot d v n k b q δ)
    (hn : 0 < n) (hg : a+2*δ < b) : d.rank (-(n:ℤ)) i < d.rank (-(n:ℤ)) k := by
  have hl := (abs_le.mp hi.left).2
  have hr := (abs_le.mp hk.left).1
  have hs := mul_lt_mul_of_pos_right hg (show (0:ℝ) < n by exact_mod_cast hn)
  exact_mod_cast (show (d.rank (-(n:ℤ)) i:ℝ) < d.rank (-(n:ℤ)) k by linarith)

theorem Shot.right_lt (hi : Shot d v n i a p δ) (hk : Shot d v n k b q δ)
    (hn : 0 < n) (hg : a+2*p+2*δ < b+2*q) : d.rank (n:ℤ) i < d.rank (n:ℤ) k := by
  have hl := (abs_le.mp hi.right).2
  have hr := (abs_le.mp hk.right).1
  have hs := mul_lt_mul_of_pos_right hg (show (0:ℝ) < n by exact_mod_cast hn)
  exact_mod_cast (show (d.rank (n:ℤ) i:ℝ) < d.rank (n:ℤ) k by linarith)

theorem Shot.drift_lt (hi : Shot d v n i a p δ) (hk : Shot d v n k b q δ)
    (hg : p+2*δ < q) : v i < v k := by
  linarith only [(abs_le.mp hi.drift).2,(abs_le.mp hk.drift).1,hg]

def Wing (d : Matrix) (v : ℤ → ℝ) (n : ℕ) :=
  ∃ x y z, v z < v x ∧ v x < v y ∧
    d.rank (-(n:ℤ)) x < d.rank (-(n:ℤ)) y ∧
    Flip (d.rank (-(n:ℤ))) (d.rank n) x z ∧ Flip (d.rank (-(n:ℤ))) (d.rank n) z y

theorem CanAim.wings (hw : CanAim d v) {l i k : ℤ} (hl : v l < v i) (hr : v i < v k) :
    ∀ᶠ n in atTop, Wing d v n := by
  let δ := min (v i - v l) (v k - v i) / 12
  have he : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have h₁ : 10*δ < v i - v l := by
    unfold δ
    linarith [min_le_left (v i-v l) (v k-v i)]
  have h₂ : 10*δ < v k - v i := by
    unfold δ
    linarith [min_le_right (v i-v l) (v k-v i)]
  let a := 2*δ-v l
  filter_upwards [hw i a δ he (by unfold a; linarith),
    hw k (a+3*δ) δ he (by unfold a; linarith),
    hw l (a+6*δ) δ he (by unfold a; linarith),eventually_gt_atTop 0]
    with n hx hy hz hn
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  exact ⟨x,y,z,hz.drift_lt hx (by linarith),hx.drift_lt hy (by linarith),
    hx.left_lt hy hn (by linarith),
    Or.inl ⟨hx.left_lt hz hn (by linarith),hz.right_lt hx hn (by linarith)⟩,
    Or.inr ⟨hy.left_lt hz hn (by linarith),hz.right_lt hy hn (by linarith)⟩⟩

end Directions.BandGap.Lift.Rank.Wild
