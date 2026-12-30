/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildAims

/-!
# Two separated meeting times with a prescribed third velocity
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v τ : ℤ → ℝ} {i j k w l : ℤ}

def Link (d : Matrix) (v τ : ℤ → ℝ) (i k j : ℤ) : Prop :=
  v j ≠ v i ∧ v j ≠ v k ∧ τ (d.hit j i) ≠ τ (d.hit j k)

def Supply (d : Matrix) (v τ : ℤ → ℝ) : Prop :=
  ∀ ⦃i k w l⦄, v i ≠ v k → v w ≠ v i → v w ≠ v k → v w ≠ v l → ∀ S : Set ℤ, S.Finite →
    ∃ j, j ∉ S ∧ v j ≠ v l ∧ Link d v τ i k j

theorem Link.symm (h : Link d v τ i k j) : Link d v τ k i j :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Windows.acquire (hw : Windows d v v) (hd : AccurateHits d v)
    (ht : Monotone τ) (hr : Ringing τ)
    (hp : v i < v k) (hwi : v w ≠ v i) (hwk : v w ≠ v k) (hwl : v w ≠ v l)
    {S : Set ℤ} (hs : S.Finite) : ∃ j, j ∉ S ∧ v j ≠ v l ∧ Link d v τ i k j := by
  obtain ⟨ε,b,he,hl,hb,hb'⟩ := aim_at hp hwi hwk (abs_pos.mpr (sub_ne_zero.mpr hwl))
  have ha := ((hw.moving w hb he hs).and
    ((fixed_square hd i he).and (fixed_square hd k he)))
  obtain ⟨n,hn,⟨j,hj,hv,hj'⟩,hi,hk⟩ :=
    (hr.and_eventually ((tendsto_add_atTop_nat 1).eventually ha)).exists
  have hne : v j ≠ v l := by
    intro h
    rw [h,abs_sub_comm] at hv
    exact hl.not_ge hv
  refine ⟨j,hj,hne,?_⟩
  have hn' : 0 < n+1 := Nat.succ_pos _
  rcases hb' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨ha,ha'⟩ := h₁.hit hd hi hj' hv hn'
    obtain ⟨hb,hb''⟩ := h₂.hit hd hk hj' hv hn'
    exact ⟨ha,hb,((ht (show d.hit j i ≤ n by omega)).trans_lt
      (hn.trans_le (ht (show (n:ℤ)+1 ≤ d.hit j k by omega)))).ne⟩
  obtain ⟨ha,ha'⟩ := h₁.hit hd hi hj' hv hn'
  obtain ⟨hb,hb''⟩ := h₂.hit hd hk hj' hv hn'
  exact ⟨ha,hb,((ht (show d.hit j k ≤ n by omega)).trans_lt
    (hn.trans_le (ht (show (n:ℤ)+1 ≤ d.hit j i by omega)))).ne'⟩

theorem Windows.supply (hw : Windows d v v) (hd : AccurateHits d v)
    (ht : Monotone τ) (hr : Ringing τ) : Supply d v τ := by
  intro i k w l hi hwi hwk hwl S hs
  rcases lt_or_gt_of_ne hi with h|h
  · exact hw.acquire hd ht hr h hwi hwk hwl hs
  obtain ⟨j,hj,hl,hk⟩ := hw.acquire hd ht hr h hwk hwi hwl hs
  exact ⟨j,hj,hl,hk.symm⟩

end Directions.BandGap.Lift.Rank.Wild
