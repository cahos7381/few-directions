/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildDrift

/-!
# Counting crossings at a fixed arbitrary rank gap
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

def Swap (ω : Ω) (t i k : ℤ) : Prop :=
  Flip (P.rank ω t) (P.rank ω (t+1)) i k

def Single (ω : Ω) : Prop :=
  ∀ ⦃i k a b⦄, P.Swap ω a i k → P.Swap ω b i k → a = b

theorem swap_symm {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k) : P.Swap ω t k i := h.symm

theorem swap_ne {ω : Ω} {t i k : ℤ} (h : P.Swap ω t i k) : i ≠ k := h.ne

theorem swap_root (ω : Ω) (t a j i k : ℤ) :
    P.Swap (P.root ω t a) j (P.rank ω t i - a) (P.rank ω t k - a) ↔
      P.Swap ω (t+j) i k := by
  simp only [Swap, Flip, P.rank_root, sub_lt_sub_iff_right, add_assoc]

def Site (d : ℤ) (ω : Ω) : Prop := P.Swap ω 0 0 d

variable (d : ℤ)

def peer (ω : Ω) (t : ℤ) : ℤ :=
  P.rank (P.follow.move t ω) (-t) d - P.rank (P.follow.move t ω) (-t) 0

theorem rank_peer (ω : Ω) (t : ℤ) : P.rank ω t (P.peer d ω t) = P.rank ω t 0 + d := by
  obtain ⟨k,hk⟩ := (P.bij ω t).2 (P.rank ω t 0 + d)
  have he := P.rank_root ω t (P.rank ω t 0) (-t) k
  rw [hk, add_sub_cancel_left, add_neg_cancel, P.initial] at he
  rw [peer, P.rank_follow, add_neg_cancel, P.initial, follow, he]
  rw [show k - P.rank ω t 0 - (0 - P.rank ω t 0) = k by omega, hk]

theorem swap_peer {ω : Ω} {t : ℤ} (h : P.Site d (P.follow.move t ω)) :
    P.Swap ω t 0 (P.peer d ω t) := by
  have he := P.swap_root ω t (P.rank ω t 0) 0 0 (P.peer d ω t)
  rw [sub_self, P.rank_peer, add_sub_cancel_left, add_zero] at he
  exact he.mp h

variable [MeasurableSpace Ω] {μ : Measure Ω} {P}

theorem Stationary.measurable_site (h : P.Stationary μ) : MeasurableSet {ω | P.Site d ω} := by
  simp only [Site, Swap, Flip, Set.ofPred_or, Set.ofPred_and]
  exact ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
    (measurableSet_lt (h.ranks _ _) (h.ranks _ _))).union
    ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
      (measurableSet_lt (h.ranks _ _) (h.ranks _ _)))

end Flow

end Directions.BandGap.Lift.Rank.Wild
