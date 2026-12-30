/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildTall

/-!
# The observed clock escapes in both directions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ} {B : ℝ}

theorem Matches.large (hm : Matches d v x u τ) (ht : Tendsto u atTop atTop)
    (hb : ∀ i, |x i| ≤ B) (a : ℤ) (R : ℝ) :
    ∀ᶠ i in atTop, v a ≠ v i → R < |τ (d.hit a i)| := by
  filter_upwards [ht.eventually (eventually_gt_atTop (u a+(B+B)*R))] with i hi hv
  by_contra! hc
  have h₁ := (abs_sub (x a) (x i)).trans (add_le_add (hb a) (hb i))
  have h₂ := mul_le_mul h₁ hc (abs_nonneg _) ((abs_nonneg _).trans h₁)
  rw [← abs_mul, ← hm hv] at h₂
  linarith only [hi,(abs_le.mp h₂).1]

structure Escapes (τ : ℤ → ℝ) : Prop where
  future : Tendsto τ atTop atTop
  past : Tendsto τ atBot atBot

theorem Matches.escapes (hm : Matches d v x u τ) (hu : Tendsto u atTop atTop)
    (hb : ∀ i, |x i| ≤ B) (h₀ : ∀ i, d.rank 0 i = i) (hd : AccurateHits d v)
    (hw : Windows d v v) {p q : ℤ} (hv : v p < v q) (ht : Monotone τ) (hz : τ 0 = 0) :
    Escapes τ := by
  let ε := (v q-v p)/2
  have hε : 0 < ε := by unfold ε; linarith
  constructor
  · apply ht.tendsto_atTop_atTop
    intro R
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((hm.large hu hb q R).and (eventually_gt_atTop q))
    obtain ⟨_,hN,_⟩ := hw p ε hε
    obtain ⟨i,hi,hi',_⟩ := fills_far hN M
    obtain ⟨hl,hq⟩ := hM i (le_of_lt (by exact_mod_cast hi))
    have hvi : v i < v q := by unfold ε at hi'; linarith [abs_le.mp hi']
    have hj := ht (hd.future (l := 0) (by simpa only [h₀]) hvi)
    rw [hz] at hj
    exact ⟨_,(lt_of_lt_of_eq (hl hvi.ne') (abs_of_nonneg hj)).le⟩
  apply ht.tendsto_atBot_atBot
  intro R
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hm.large hu hb p (-R)).and (eventually_gt_atTop p))
  obtain ⟨_,hN,_⟩ := hw q ε hε
  obtain ⟨i,hi,hi',_⟩ := fills_far hN M
  obtain ⟨hl,hp⟩ := hM i (le_of_lt (by exact_mod_cast hi))
  have hvi : v p < v i := by unfold ε at hi'; linarith [abs_le.mp hi']
  have hj := ht (hd.past (l := 0) (by simpa only [h₀]) hvi).le
  rw [hz] at hj
  exact ⟨_,(neg_lt_neg_iff.mp (lt_of_lt_of_eq (hl hvi.ne) (abs_of_nonpos hj))).le⟩

end Directions.BandGap.Lift.Rank.Wild
