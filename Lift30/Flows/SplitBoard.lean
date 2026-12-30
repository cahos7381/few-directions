/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.SplitOrder

/-!
# Rank changes at one step of a refined reversal
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Function
variable {P : Finset ℂ} {x y z p q : ℂ} {i j B : ℕ}

def ordinal (P : Finset ℂ) (i : ℕ) (x : ℂ) := (prev P i x).card

theorem Clean.comp (hp : Clean P) (hx : x∈P) (hy : y∈P) (hne : x ≠ y) (i : ℕ) :
    beforeAt P i x y ∨ beforeAt P i y x := by
  unfold beforeAt
  rw [moment_symm P y x]
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hne) with h|h <;>
    rcases lt_or_ge (moment P x y) i with ht|ht <;> tauto

theorem Clean.less (hp : Clean P) (hx : x∈P) (hy : y∈P) (he : beforeAt P i x y) :
    ordinal P i x < ordinal P i y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hp.trans hz hx hy hzx he⟩
  intro hs
  exact beforeAt_irrefl P i x (mem_filter.mp (hs (mem_filter.mpr ⟨hx,he⟩))).2

theorem Clean.iff (hp : Clean P) (hx : x∈P) (hy : y∈P) :
    ordinal P i x < ordinal P i y ↔ beforeAt P i x y := by
  refine ⟨fun hh => ?_,hp.less hx hy⟩
  rcases hp.comp hx hy (ne_of_apply_ne (ordinal P i) hh.ne) i with h|h
  · exact h
  exact False.elim (hh.not_gt (hp.less hy hx h))

theorem Clean.board (hp : Clean P) (i : ℕ) : Ungar.Board P (ordinal P i) := by
  constructor
  · intro x hx
    exact card_lt_card ⟨filter_subset ..,fun hs =>
      beforeAt_irrefl P i x (mem_filter.mp (hs hx)).2⟩
  intro x hx y hy he
  by_contra hne
  rcases hp.comp hx hy hne i with h|h
  · exact (hp.less hx hy h).ne he
  exact (hp.less hy hx h).ne he.symm

theorem Clean.earlier (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (h : beforeAt P i x y) :
    spot P i x < spot P i y := Int.ofNat_lt.mpr (hp.less hx hy h)

theorem Clean.place_inj (hp : Clean P) (i : ℕ) : Set.InjOn (spot P i) ↑P :=
  fun _ hx _ hy he => (hp.board i).inj hx hy (Int.ofNat_inj.mp he)

def fires (P : Finset ℂ) (i : ℕ) (p : ℂ) : Prop := ∃ q, Event P i p q

def jump (P : Finset ℂ) (i : ℕ) (p : ℂ) := spot P (i+1) p-spot P i p

theorem prev_iff : x∈prev P i p ↔ x∈P ∧ beforeAt P i x p := mem_filter

namespace Clean
variable (hP : Clean P)
include hP

theorem other (h : Event P i p q) (hx : x≠q) :
    x∈prev P (i+1) p ↔ x∈prev P i p := by
  by_cases he : x∈P
  · rw [prev_iff,prev_iff]
    by_cases hxp : x=p
    · simp [hxp,beforeAt_irrefl]
    have hn : moment P x p≠i := fun ht => hx (hP.unique h
      (Event.flip ⟨he,h.fst,hxp,ht⟩)).symm
    unfold beforeAt
    rw [show (i+1≤moment P x p) = (i≤moment P x p) by apply propext;omega,
      show (moment P x p < i+1)=(moment P x p < i) by apply propext;omega]
  simp [prev_iff,he]

theorem right_exchange (h : Event P i p q) (hs : p.re<q.re) :
    prev P (i+1) p= insert q (prev P i p) ∧ prev P i q=insert p (prev P (i+1) q) ∧
    q∉prev P i p ∧ p∉prev P (i+1) q := by
  have hp₁ : q∈prev P (i+1) p :=
    prev_iff.mpr ⟨h.snd,.inr ⟨hs,by rw [h.flip.at_tick];omega⟩⟩
  have hq₁ : p∈prev P i q := prev_iff.mpr ⟨h.fst,.inl ⟨hs,h.at_tick.ge⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    rcases eq_or_ne x q with rfl|hne
    · simp [hp₁]
    simp [hne,hP.other h hne]
  · ext x
    rcases eq_or_ne x p with rfl|hne
    · simp [hq₁]
    simp [hne,hP.other h.flip hne]
  · simp [prev_iff,beforeAt,h.flip.at_tick,hs.not_gt]
  simp [prev_iff,beforeAt,h.at_tick,hs.not_gt]

theorem right_step (h : Event P i p q) (hs : p.re<q.re) :
    jump P i p=1 ∧ jump P i q= -1 ∧ spot P i q=spot P i p+1 := by
  obtain ⟨a,b,c,d⟩ := hP.right_exchange h hs
  have hu : spot P i p<spot P i q :=
    hP.earlier h.fst h.snd (.inl ⟨hs,h.at_tick.ge⟩)
  have hv : spot P (i+1) q<spot P (i+1) p :=
    hP.earlier h.snd h.fst (.inr ⟨hs,by rw [h.flip.at_tick];omega⟩)
  have h₁ : jump P i p=1 := by simp [jump,spot,a,card_insert_of_notMem c]
  have h₂ : jump P i q= -1 := by rw [jump,spot,spot,b,card_insert_of_notMem d];omega
  exact ⟨h₁,h₂,by unfold jump at *;omega⟩

theorem swap (h : Event P i p q) :
    (jump P i p=1 ∨ jump P i p= -1) ∧ jump P i q= -jump P i p ∧
    spot P i q=spot P i p+jump P i p ∧ spot P (i+1) p=spot P i q := by
  rcases lt_or_gt_of_ne (hP.re_ne h.fst h.snd h.ne) with hs|hs
  · have := hP.right_step h hs
    unfold jump at *
    omega
  have := hP.right_step h.flip hs
  unfold jump at *
  omega

end Clean

end Directions.BandGap.Lift.Rank.Projection
