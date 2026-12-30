/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSeparate
public import Frontier.Flows.WildHits

/-!
# A canonical successor among particles of the same drift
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

def Separated (ω : Ω) : Prop :=
  ∀ t i k, P.Swap ω t i k → P.speed ω i ≠ P.speed ω k

def Follows (ω : Ω) (i k : ℤ) : Prop :=
  i < k ∧ P.speed ω i = P.speed ω k ∧
    ∀ j : ℤ, i < j → j < k → P.speed ω i ≠ P.speed ω j

def renumber (ω : Ω) (t a i : ℤ) : ℤ := P.rank ω t i - a

theorem renumber_bij (ω : Ω) (t a : ℤ) : Bijective (P.renumber ω t a) := by
  constructor
  · intro i k he
    exact (P.bij ω t).1 (sub_left_inj.mp he)
  · intro y
    obtain ⟨x,hx⟩ := (P.bij ω t).2 (y + a)
    exact ⟨x, by rw [renumber, hx, add_sub_cancel_right]⟩

variable {P} {ω : Ω} {t a i k l : ℤ}

theorem Follows.unique (h : P.Follows ω i k) (h' : P.Follows ω i l) : k = l := by
  rcases lt_trichotomy k l with hl|hl|hl
  · exact (h'.2.2 k h.1 hl h.2.1).elim
  · exact hl
  · exact (h.2.2 l h'.1 hl h'.2.1).elim

theorem follower_of_noninjective (h : ¬Injective (P.speed ω)) :
    ∃ i k, P.Follows ω i k := by
  have he : ∃ i k, i < k ∧ P.speed ω i = P.speed ω k := by
    unfold Injective at h
    push Not at h
    obtain ⟨i,k,he,hne⟩ := h
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ⟨i,k,hl,he⟩
    · exact ⟨k,i,hl,he.symm⟩
  obtain ⟨x,y,hlt,heq⟩ := he
  obtain ⟨z,⟨hz,hz'⟩,hh⟩ := Int.exists_least_of_bdd
    (P := fun z => x < z ∧ P.speed ω x = P.speed ω z)
    ⟨x,fun _ h => h.1.le⟩ ⟨y,hlt,heq⟩
  exact ⟨x,z,hz,hz',fun j hj hj' hj'' => hj'.not_ge (hh _ ⟨hj,hj''⟩)⟩

theorem Separated.order (h : P.Separated ω) (he : P.speed ω i = P.speed ω k)
    (t a : ℤ) : P.renumber ω t a i < P.renumber ω t a k ↔ i < k := by
  by_cases hne : i = k
  · simp [hne]
  have ha : ∀ j, ¬P.Swap ω j i k := fun j hj => h j i k hj he
  rw [renumber, renumber, sub_lt_sub_iff_right]
  rcases le_total t 0 with ht|ht
  · simpa only [P.initial] using stable_order (F := P) (ω := ω) ht hne (fun j _ _ => ha j)
  simpa only [P.initial] using
    (stable_order (F := P) (ω := ω) ht hne (fun j _ _ => ha j)).symm

theorem Separated.follows (h : P.Separated ω) (t a i k : ℤ) :
    P.Follows (P.root ω t a) (P.renumber ω t a i) (P.renumber ω t a k) ↔
      P.Follows ω i k := by
  have hs (x : ℤ) : P.speed (P.root ω t a) (P.renumber ω t a x) = P.speed ω x :=
    P.speed_root ω t a x
  unfold Follows
  rw [hs, hs]
  constructor
  · rintro ⟨hlt,he,hh⟩
    refine ⟨(h.order he t a).mp hlt,he,?_⟩
    intro j hj hj' he'
    exact hh _ ((h.order he' t a).mpr hj) ((h.order (he'.symm.trans he) t a).mpr hj')
      (he'.trans (hs j).symm)
  · rintro ⟨hlt,he,hh⟩
    refine ⟨(h.order he t a).mpr hlt,he,?_⟩
    intro j hj hj' he'
    obtain ⟨u,rfl⟩ := (P.renumber_bij ω t a).2 j
    rw [hs] at he'
    exact hh u ((h.order he' t a).mp hj) ((h.order (he'.symm.trans he) t a).mp hj') he'

end Flow

end Directions.BandGap.Lift.Rank.Wild
