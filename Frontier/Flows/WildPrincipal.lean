/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildMirror
public import Frontier.Flows.WildPeak

/-!
# Three distinct velocities suffice without any noncollapse hypothesis
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {s : Scale}

theorem Realizes.maximum {t X U : Clock} (he : Realizes d v t X U)
    (hs : Reads s t) (hx : RankedX v X) (hd : AccurateHits d v)
    (hw : Windows d v v) {p q r : ℤ} (hl : v p < v q) (hr : v q < v r) :
    ∃ h, ∀ e, s.le e h := by
  have ht₁ := hw.canAim.joined hl hr
  have ht₂ := hw.canAim.rev.joined (show (-v) r < (-v) q from neg_lt_neg hr)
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
      have ha := h₁.controls hd ih hs he hx
      have hb := h₂.right hd ih hs he hx
      intro k hkl hkr
      by_cases hk : k = -((N+m:ℕ):ℤ)-1
      · exact hk ▸ ha
      by_cases hk' : k = ((N+m:ℕ):ℤ)-1
      · exact hk' ▸ hb
      exact ih _ (by omega) (by omega)
  exact ⟨h,fun e => hc (e.natAbs + 2) _ (by omega) (by omega)⟩


theorem AccurateHits.before (hd : AccurateHits d v) {p q : ℤ} (hv : v p < v q) :
    d.rank (d.hit q p) q < d.rank (d.hit q p) p := by
  rcases lt_or_gt_of_ne ((hd.distinct (d.hit q p)).ne (ne_of_apply_ne v hv.ne')) with he|he
  · exact he
  have hh := hd.past he hv
  rw [hd.symm hv.ne] at hh
  exact (lt_irrefl _ hh).elim

namespace Drawing
variable {B : ℝ} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem Reads.ranked (h : Reads x S w) (hd : (system B).Travelling x) :
    RankedX ((system B).speed x) (Xcoord S w) := by
  intro i k hi
  let j := (system B).contact x k i
  have hh : (system B).rank x j k < (system B).rank x j i :=
    (hd.grid h.single).before hi
  filter_upwards [h.ranks j i,h.ranks j k,h.swap (hd.contacts hi.ne')] with n ha hb hs
  exact (S n).order_at _ hs (by rw [hb,ha]; exact hh)

theorem Reads.principal (h : Reads x S w) (hd : (system B).Travelling x)
    (hw : Windows ((system B).grid x) ((system B).speed x) ((system B).speed x))
    (h₃ : (system B).Three x) : Peak (clockData x) (pivot (clockData x)) := by
  obtain ⟨a,b,c,hl,hr⟩ := h₃.sorted
  apply pivot_peak
  exact (h.realizes hd).maximum h.observes.reads (h.ranked hd) (hd.grid h.single) hw hl hr

end Drawing

end Directions.BandGap.Lift.Rank.Wild
