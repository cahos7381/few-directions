/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildExtend

/-!
# Three drift values force a largest clock scale with no time-stationarity assumption
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

variable {d : Matrix} {v : ℤ → ℝ} {s : Scale}

theorem TransitiveHits.maximum (ht : TransitiveHits d v s) (hd : AccurateHits d v)
    (hw : Windows d v v) {p q r : ℤ} (hl : v p < v q) (hr : v q < v r) :
    ∃ h, ∀ e, s.le e h := by
  have ht₁ := hw.canAim.wings hl hr
  have ht₂ := hw.canAim.rev.wings (show (-v) r < (-v) q from neg_lt_neg hr)
    (show (-v) q < (-v) p from neg_lt_neg hl)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht₁.and ht₂)
  obtain ⟨h,_,hh⟩ := s.maximal (Icc (-(N:ℤ)) (N:ℤ))
    ⟨0,mem_Icc.mpr (by omega)⟩
  have hc (m : ℕ) : Covers s h (N+m) := by
    induction m with
    | zero =>
      intro k h₁ h₂
      exact hh k (mem_Icc.mpr (by omega))
    | succ m ih =>
      obtain ⟨h₁,h₂⟩ := hN (N+m) (Nat.le_add_right ..)
      have ha := ht.extend_left hd ih h₁
      have hb := ht.extend_right hd ih h₂
      intro k hkl hkr
      by_cases hk : k = -((N+m:ℕ):ℤ)-1
      · exact hk ▸ ha
      by_cases hk' : k = ((N+m:ℕ):ℤ)-1
      · exact hk' ▸ hb
      exact ih _ (by omega) (by omega)
  exact ⟨h,fun e => hc (e.natAbs + 2) _ (by omega) (by omega)⟩

theorem Flow.Three.sorted {Ω : Type*} {P : Flow Ω} {ω : Ω} (h : P.Three ω) :
    ∃ a b c, P.speed ω a < P.speed ω b ∧ P.speed ω b < P.speed ω c := by
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := h
  rcases lt_or_gt_of_ne (hxy) with h|h
  · rcases lt_or_gt_of_ne (hyz) with h'|h'
    · exact ⟨x,y,z,h,h'⟩
    rcases lt_or_gt_of_ne (hxz) with h''|h''
    · exact ⟨x,z,y,h'',h'⟩
    exact ⟨z,x,y,h'',h⟩
  rcases lt_or_gt_of_ne (hxz) with h'|h'
  · exact ⟨y,x,z,h,h'⟩
  rcases lt_or_gt_of_ne (hyz) with h''|h''
  · exact ⟨y,z,x,h'',h'⟩
  exact ⟨z,y,x,h'',h⟩


theorem Flow.Three.maximum {Ω : Type*} {P : Flow Ω} {ω : Ω}
    (h : P.Three ω) (hd : P.Travelling ω) (hs : P.Single ω)
    (hw : Windows (P.grid ω) (P.speed ω) (P.speed ω))
    (ht : TransitiveHits (P.grid ω) (P.speed ω) s) :
    ∃ j, ∀ i, s.le i j := by
  obtain ⟨a,b,c,hl,hr⟩ := h.sorted
  exact ht.maximum (hd.grid hs) hw hl hr

end Directions.BandGap.Lift.Rank.Wild
