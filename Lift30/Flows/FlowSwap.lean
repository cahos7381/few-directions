/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowDrift

/-!
# Crossings, neighbors and their locations in the stationary rank diagram
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

def Swap (ω : Ω) (t i k : ℤ) : Prop :=
  Flip (P.rank ω t) (P.rank ω (t+1)) i k

def Single (ω : Ω) : Prop :=
  ∀ ⦃i k a b⦄, P.Swap ω a i k → P.Swap ω b i k → a = b

/-- The lower end of an adjacent transposition is at the root. -/
def Site (ω : Ω) : Prop := P.rank ω 1 1 < P.rank ω 1 0

theorem swap_symm {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k) : P.Swap ω t k i := h.symm

theorem swap_ne {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k) : i ≠ k := h.ne

theorem swap_root (ω : Ω) (t a j i k : ℤ) :
    P.Swap (P.root ω t a) j (P.rank ω t i - a) (P.rank ω t k - a) ↔
      P.Swap ω (t+j) i k := by
  simp only [Swap, Flip, P.rank_root, sub_lt_sub_iff_right, add_assoc]

theorem swap_left {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k)
    (hl : P.rank ω t i < P.rank ω t k) :
    P.rank ω t k = P.rank ω t i + 1 ∧
    P.rank ω (t+1) i = P.rank ω t k ∧ P.rank ω (t+1) k = P.rank ω t i := by
  have hi := abs_le.mp (P.step ω t i)
  have hk := abs_le.mp (P.step ω t k)
  unfold Swap Flip at h
  omega

theorem swap_matching {ω : Ω} {t i k l : ℤ} (hk : P.Swap ω t i k)
    (hl : P.Swap ω t i l) : k = l := by
  apply (P.bij ω t).1
  have he (a : ℤ) (h : P.Swap ω t i a) : P.rank ω (t+1) i = P.rank ω t a := by
    rcases lt_or_gt_of_ne ((P.bij ω t).1.ne (P.swap_ne h)) with ha|ha
    · exact (P.swap_left h ha).2.1
    exact (P.swap_left (P.swap_symm h) ha).2.2
  exact (he _ hk).symm.trans (he _ hl)

theorem site_iff (ω : Ω) : P.Site ω ↔ P.Swap ω 0 0 1 := by
  simp [Site, Swap, Flip, P.initial]

theorem site_of_left {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k)
    (hl : P.rank ω t i < P.rank ω t k) :
    P.Site (P.root ω t (P.rank ω t i)) := by
  have he := P.swap_root ω t (P.rank ω t i) 0 i k
  rw [sub_self, (P.swap_left h hl).1, add_sub_cancel_left, add_zero] at he
  exact (P.site_iff _).mpr (he.mpr h)

def peer (ω : Ω) (t : ℤ) : ℤ :=
  P.rank (P.follow.move t ω) (-t) 1 - P.rank (P.follow.move t ω) (-t) 0

theorem rank_peer (ω : Ω) (t : ℤ) : P.rank ω t (P.peer ω t) = P.rank ω t 0 + 1 := by
  obtain ⟨k,hk⟩ := (P.bij ω t).2 (P.rank ω t 0 + 1)
  have he := P.rank_root ω t (P.rank ω t 0) (-t) k
  rw [hk, add_sub_cancel_left, add_neg_cancel, P.initial] at he
  rw [peer, P.rank_follow, add_neg_cancel, P.initial, follow, he]
  rw [show k - P.rank ω t 0 - (0 - P.rank ω t 0) = k by omega, hk]

theorem swap_peer {ω : Ω} {t : ℤ} (h : P.Site (P.follow.move t ω)) :
    P.Swap ω t 0 (P.peer ω t) := by
  have he := P.swap_root ω t (P.rank ω t 0) 0 0 (P.peer ω t)
  rw [sub_self, P.rank_peer, add_sub_cancel_left, add_zero] at he
  exact he.mp ((P.site_iff _).mp h)

variable [MeasurableSpace Ω] {μ : Measure Ω} {P}

theorem Stationary.measurable_site (h : P.Stationary μ) : MeasurableSet {ω | P.Site ω} :=
  measurableSet_lt (h.ranks _ _) (h.ranks _ _)

end Flow

end Directions.BandGap.Lift.Rank
