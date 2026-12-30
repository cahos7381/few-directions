module

public import Lift30.Ranks.RankFlowRows

/-! # A measurable choice of the exchange partner along the root particle -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift

open Rank

namespace Rank.Flow

variable {Ω : Type*} (F : Flow Ω)

/-- The current neighbor on the side of motion, using the right on idle steps. -/
def side (ω : Ω) (j : ℤ) : ℤ :=
  if F.rank ω (j+1) 0 < F.rank ω j 0 then -1 else 1

def mate (ω : Ω) (j : ℤ) : ℤ :=
  F.rank (F.follow.move j ω) (-j) (F.side ω j) - F.rank (F.follow.move j ω) (-j) 0

theorem rank_mate (ω : Ω) (j : ℤ) :
    F.rank ω j (F.mate ω j) = F.rank ω j 0 + F.side ω j := by
  obtain ⟨k,hk⟩ := (F.bij ω j).2 (F.rank ω j 0 + F.side ω j)
  have he := F.rank_root ω j (F.rank ω j 0) (-j) k
  rw [hk,add_sub_cancel_left,add_neg_cancel,F.initial] at he
  rw [mate,F.rank_follow,add_neg_cancel,F.initial,follow,he]
  rw [show k - F.rank ω j 0 - (0 - F.rank ω j 0) = k by omega,hk]

theorem mate_ne (ω : Ω) (j : ℤ) : F.mate ω j ≠ 0 := by
  intro h
  have he := F.rank_mate ω j
  rw [h,side] at he
  split at he <;> omega

theorem mate_eq {ω : Ω} {j k : ℤ} (h : F.Swap ω j 0 k) : F.mate ω j = k := by
  apply (F.bij ω j).1
  rw [F.rank_mate,side]
  rcases lt_or_gt_of_ne ((F.bij ω j).1.ne (F.swap_ne h)) with he|he
  · obtain ⟨h₁,h₂,_⟩ := F.swap_left h he
    split <;> omega
  obtain ⟨h₁,_,h₂⟩ := F.swap_left h.symm he
  split <;> omega

theorem mate_follow (ω : Ω) (j k : ℤ) :
    F.relabel ω j (F.rank ω j 0) (F.mate ω (j+k)) = F.mate (F.follow.move j ω) k := by
  apply (F.bij (F.follow.move j ω) k).1
  have hs : F.side (F.follow.move j ω) k = F.side ω (j+k) := by
    simp only [side,F.rank_follow,sub_lt_sub_iff_right,add_assoc]
  rw [F.rank_mate,hs,F.rank_follow,F.relabel_apply,follow,F.rank_root,F.rank_mate]
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω} {F}

theorem Stationary.measurable_mate (h : F.Stationary μ) (j : ℤ) :
    Measurable (fun ω => F.mate ω j) := by
  have hs : Measurable (fun ω => F.side ω j) :=
    Measurable.ite (measurableSet_lt (h.ranks _ _) (h.ranks _ _))
      measurable_const measurable_const
  exact (measurable_switch hs (F:=fun i ω => F.rank (F.follow.move j ω) (-j) i)
    (fun i => (h.ranks _ i).comp (h.follow_measurable j))).sub
    ((h.ranks _ _).comp (h.follow_measurable j))

end Rank.Flow

variable {Ω E : Type*} [NormedField E]

def mateLog (F : Flow Ω) (V : Ω → ℤ → E) (ω : Ω) (j : ℤ) : ℝ :=
  Real.log ‖V ω (F.mate ω j) - V ω 0‖

end Directions.BandGap.Lift
