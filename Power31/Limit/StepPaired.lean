/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average

namespace Wild.Flow
variable {Ω : Type*}

def UniquePartners (P : Flow Ω) (x : Ω) :=
  ∀ ⦃t i k a : ℤ⦄, P.Swap x t i k → P.Swap x t i a → k = a

def UnitSteps (P : Flow Ω) (x : Ω) :=
  ∀ t i : ℤ, |P.rank x (t+1) i - P.rank x t i| ≤ 1

def Paired (P : Flow Ω) (x : Ω) :=
  P.rank x 1 0 ≠ 0 → P.Swap x 0 0 1 ∨ P.Swap x 0 (-1) 0

end Wild.Flow

namespace Wild.Drawing
open Projection.Raw
variable {B : ℝ} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {j i k : ℤ}

theorem Reads.passed (h : Reads x S w)
    (h₁ : (system B).rank x j i < (system B).rank x j k)
    (h₂ : (system B).rank x j k ≤ (system B).rank x (j+1) i) :
    (system B).Swap x j i k := by
  obtain ⟨n,hi,hk,hi',hs⟩ :=
    ((h.ranks j i).and ((h.ranks j k).and ((h.ranks (j+1) i).and (h.swap_iff j i k)))).exists
  rw [← hi,← hk,(S n).rank_at,(S n).rank_at,sub_lt_sub_iff_right] at h₁
  rw [← hk,← hi',(S n).rank_at,(S n).rank_at,sub_le_sub_iff_right,←add_assoc] at h₂
  exact hs.mp (((S n).swap_iff _ _ _ _).mpr (Projection.Raw.passed (S n).regular h₁ h₂))

theorem Reads.passed_reverse (h : Reads x S w)
    (h₁ : (system B).rank x (j+1) i < (system B).rank x (j+1) k)
    (h₂ : (system B).rank x (j+1) k ≤ (system B).rank x j i) :
    (system B).Swap x j i k := by
  obtain ⟨n,hi,hk,hi',hs⟩ :=
    ((h.ranks (j+1) i).and ((h.ranks (j+1) k).and ((h.ranks j i).and (h.swap_iff j i k)))).exists
  rw [← hi,← hk,(S n).rank_at,(S n).rank_at,sub_lt_sub_iff_right,←add_assoc] at h₁
  rw [← hk,← hi',(S n).rank_at,(S n).rank_at,sub_le_sub_iff_right,←add_assoc] at h₂
  exact hs.mp (((S n).swap_iff _ _ _ _).mpr (Projection.Raw.passed_reverse (S n).regular h₁ h₂))

theorem Reads.unit_steps (h : Reads x S w) (hu : (system B).UniquePartners x) :
    (system B).UnitSteps x := by
  intro t i
  rw [abs_le]
  constructor
  · by_contra! hn
    obtain ⟨k,hk⟩ := ((system B).bij x (t+1)).2 ((system B).rank x (t+1) i + 1)
    obtain ⟨l,hl⟩ := ((system B).bij x (t+1)).2 ((system B).rank x (t+1) i + 2)
    have he := hu (h.passed_reverse (j:=t) (i:=i) (k:=k)
        (hk.symm ▸ by exact lt_add_one _) (hk.trans_le (by omega)))
      (h.passed_reverse (k:=l) (by rw [hl];omega) (hl.trans_le (by omega)))
    subst l
    omega
  · by_contra! hn
    obtain ⟨k,hk⟩ := ((system B).bij x t).2 ((system B).rank x t i + 1)
    obtain ⟨l,hl⟩ := ((system B).bij x t).2 ((system B).rank x t i + 2)
    have he := hu (h.passed (j:=t) (i:=i) (k:=k)
        (hk.symm ▸ by exact lt_add_one _) (hk.trans_le (by omega)))
      (h.passed (k:=l) (by rw [hl];omega) (hl.trans_le (by omega)))
    subst l
    omega

theorem Reads.paired (h : Reads x S w) (hu : (system B).UniquePartners x) :
    (system B).Paired x := by
  intro hn
  change (system B).rank x 1 0 ≠ 0 at hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · right
    obtain ⟨k,hk⟩ := ((system B).bij x 1).2 0
    have ha := h.passed_reverse (i:=0) (k:=k) (j:=0) (hl.trans_eq hk.symm)
      (hk.trans_le ((system B).initial x 0).symm.le)
    have hb := h.unit_steps hu 0 k
    have hc : k = -1 := by
      unfold Flow.Swap Flip at ha
      rw [(system B).initial,(system B).initial] at ha
      rw [(system B).initial,abs_le] at hb
      simp only [zero_add] at ha hb
      omega
    exact hc ▸ ha.symm
  left
  exact h.passed (((system B).initial x 0).trans_lt ((show (0:ℤ)<1 by decide).trans_eq
    ((system B).initial x 1).symm)) (((system B).initial x 1).trans_le (by rw [zero_add];omega))

end Wild.Drawing
end Directions.BandGap.Lift.Rank
