/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildMoving

/-!
# Choosing which side has met a third velocity at the sampled column
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {i j : ℤ} {n : ℕ} {ε p q w b : ℝ}

def Earlier (p w b ε : ℝ) :=
  w+ε < p ∧ b+2*ε < p ∨ p+ε < w ∧ p+2*ε < b

def Later (p w b ε : ℝ) :=
  w+ε < p ∧ p+2*ε < b ∨ p+ε < w ∧ b+2*ε < p

theorem aim_at (hp : p < q) (hw : w ≠ p) (hw' : w ≠ q) {r : ℝ} (hr : 0 < r) :
    ∃ ε b, 0 < ε ∧ ε < r ∧ b ≠ w ∧
      (Earlier p w b ε ∧ Later q w b ε ∨ Later p w b ε ∧ Earlier q w b ε) := by
  let t := min r (min (q-p) (min |w-p| |w-q|))
  let ε := t/10
  have ht : 0 < t := lt_min hr (lt_min (sub_pos.mpr hp)
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hw)) (abs_pos.mpr (sub_ne_zero.mpr hw'))))
  have hε : 0 < ε := by unfold ε; linarith
  have h : 9*ε < r ∧ 9*ε < q-p ∧ 9*ε < |w-p| ∧ 9*ε < |w-q| := by
    simp only [← lt_min_iff]
    change 9*ε < t
    unfold ε
    linarith
  obtain ⟨hr,hg,h₁,h₂⟩ := h
  rcases lt_or_gt_of_ne hw with hl|hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at h₁
    exact ⟨ε,p+3*ε,hε,by linarith,by linarith,.inr
      ⟨.inl ⟨by linarith,by linarith⟩,.inl ⟨by linarith,by linarith⟩⟩⟩
  rw [abs_of_pos (sub_pos.mpr hl)] at h₁
  rcases lt_or_gt_of_ne hw' with hu|hu
  · rw [abs_of_neg (sub_neg.mpr hu)] at h₂
    exact ⟨ε,p-3*ε,hε,by linarith,by linarith,.inr
      ⟨.inr ⟨by linarith,by linarith⟩,.inl ⟨by linarith,by linarith⟩⟩⟩
  rw [abs_of_pos (sub_pos.mpr hu)] at h₂
  exact ⟨ε,p+3*ε,hε,by linarith,by linarith,.inl
    ⟨.inr ⟨by linarith,by linarith⟩,.inr ⟨by linarith,by linarith⟩⟩⟩

theorem Earlier.hit (h : Earlier (v i) w b ε) (hd : AccurateHits d v)
    (hi : Square d n i (v i) ε) (hj : Square d n j b ε) (hv : |v j-w| ≤ ε) (hn : 0 < n) :
    v j ≠ v i ∧ d.hit j i < n := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have h : v j < v i := by linarith [abs_le.mp hv]
    exact ⟨h.ne,hd.past (hj.lt hi hn hb) h⟩
  have h : v i < v j := by linarith [abs_le.mp hv]
  rw [hd.symm h.ne']
  exact ⟨h.ne',hd.past (hi.lt hj hn hb) h⟩

theorem Later.hit (h : Later (v i) w b ε) (hd : AccurateHits d v)
    (hi : Square d n i (v i) ε) (hj : Square d n j b ε) (hv : |v j-w| ≤ ε) (hn : 0 < n) :
    v j ≠ v i ∧ (n:ℤ) ≤ d.hit j i := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have h : v j < v i := by linarith [abs_le.mp hv]
    rw [hd.symm h.ne]
    exact ⟨h.ne,hd.future (hi.lt hj hn hb) h⟩
  have h : v i < v j := by linarith [abs_le.mp hv]
  exact ⟨h.ne',hd.future (hj.lt hi hn hb) h⟩

end Directions.BandGap.Lift.Rank.Wild
