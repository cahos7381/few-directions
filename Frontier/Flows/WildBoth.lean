/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBands

/-!
# Divergence at both spatial ends
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ}

def backwards (x : ℤ → ℝ) (i : ℤ) := -x (-i)

def reverseSpace (d : Matrix) : Matrix where
  rank j i := -d.rank j (-i)
  hit i k := d.hit (-i) (-k)

theorem TwoBands.back (h : TwoBands v x) : TwoBands (backwards v) (backwards x) := by
  obtain ⟨a,b,ε,δ,he,hd,hb⟩ := h
  refine ⟨-b,-a,ε,δ,he,hd,?_⟩
  intro i k hi hk
  simp only [backwards,neg_neg,neg_sub_neg] at hi hk ⊢
  rw [abs_sub_comm] at hi hk
  exact hb _ _ hk hi

theorem Windows.back (h : Windows d v v) :
    Windows (reverseSpace d) (backwards v) (backwards v) := by
  intro q ε he
  obtain ⟨N,h₁,h₂⟩ := h (-q) ε he
  have shift (i : ℤ) (hs : Site d v (v (-q)) (v (-q)) ε N (-i)) :
      Site (reverseSpace d) (backwards v) (backwards v q) (backwards v q) ε N i := by
    refine ⟨?_,fun j hj => ?_⟩
    · simpa only [backwards,neg_sub_neg,abs_sub_comm (v (-q))] using hs.1
    have hh := hs.2 j hj
    simp only [reverseSpace,backwards,Int.cast_neg]
    rw [show -((d.rank j (-i):ℤ):ℝ)-i-j*(-v (-q)) =
      -((d.rank j (-i):ℝ)-(-i:ℤ)-j*v (-q)) by push_cast; ring,abs_neg]
    exact hh
  exact ⟨N,h₂.mono shift,h₁.mono (fun i hi => shift (-i) (by simpa))⟩

theorem TwoBands.ends (hb : TwoBands v x) (hw : Windows d v v) (hl : Levels d x u τ)
    (hu : Monotone u) (ht : Monotone τ) (hj : ∃ j, 0 < τ j) : TwoEnds u := by
  refine ⟨hb.rising hw hl hu ht hj,?_⟩
  have hr : Levels (reverseSpace d) (backwards x) (backwards u) τ := by
    intro j i k hi
    change -d.rank j (-i) < -d.rank j (-k) at hi
    simp only [backwards]
    linarith only [hl (neg_lt_neg_iff.mp hi)]
  have hm : Monotone (backwards u) := fun _ _ h => neg_le_neg (hu (neg_le_neg h))
  have hh := (hb.back.rising hw.back hr hm ht hj)
  simpa only [comp_def,backwards,neg_neg] using
    (tendsto_neg_atTop_atBot.comp (hh.comp tendsto_neg_atBot_atTop))

end Directions.BandGap.Lift.Rank.Wild
