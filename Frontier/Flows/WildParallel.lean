/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildEscape

/-!
# Equal-velocity particles have identical limiting abscissae
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ} {i k : ℤ}

theorem Escapes.bracket (h : Escapes τ) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    ∃ j l, b-τ j*a < -c ∧ c < b-τ l*a := by
  rcases lt_or_gt_of_ne ha with ha|ha
  · obtain ⟨j,hj⟩ := (h.past.eventually (eventually_lt_atBot ((b+c)/a))).exists
    obtain ⟨l,hl⟩ := (h.future.eventually (eventually_gt_atTop ((b-c)/a))).exists
    exact ⟨j,l,by linarith only [(lt_div_iff_of_neg ha).mp hj],
      by linarith only [(div_lt_iff_of_neg ha).mp hl]⟩
  obtain ⟨j,hj⟩ := (h.future.eventually (eventually_gt_atTop ((b+c)/a))).exists
  obtain ⟨l,hl⟩ := (h.past.eventually (eventually_lt_atBot ((b-c)/a))).exists
  exact ⟨j,l,by linarith only [(div_lt_iff₀ ha).mp hj],by linarith only [(lt_div_iff₀ ha).mp hl]⟩

theorem Levels.fixed (hl : Levels d x u τ) (ht : Escapes τ)
    (hs : ∀ j, d.rank j i < d.rank j k) : x i = x k := by
  by_contra! h
  obtain ⟨_,j,_,hj⟩ := ht.bracket (sub_ne_zero.mpr h) (u i - u k) 0
  linarith only [hl (hs j),hj]

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω}

theorem Separated.parallel (hs : P.Separated ω) (hl : Levels (P.grid ω) x u τ)
    (ht : Escapes τ) (he : P.speed ω i = P.speed ω k) : x i = x k := by
  have hf (j : ℤ) : P.rank ω j i < P.rank ω j k ↔ i < k := by
    by_cases h : i = k
    · simp [h]
    have ha (l) : ¬P.Swap ω l i k := fun h => hs _ _ _ h he
    have hb : P.rank ω j i < P.rank ω j k ↔ P.rank ω 0 i < P.rank ω 0 k := by
      rcases le_total j 0 with hj|hj
      · exact stable_order hj h fun l _ _ => ha l
      exact (stable_order hj h fun l _ _ => ha l).symm
    simpa only [P.initial] using hb
  rcases lt_trichotomy i k with hi|hi|hi
  · exact hl.fixed ht fun j => (hf j).mpr hi
  · rw [hi]
  exact (hl.fixed ht fun j => lt_of_le_of_ne (le_of_not_gt (mt (hf j).mp hi.not_gt))
    ((P.bij ω j).1.ne hi.ne)).symm

end Flow

end Directions.BandGap.Lift.Rank.Wild
