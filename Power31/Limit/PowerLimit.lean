/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerActivity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

variable {B : ℝ} {D : ℕ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem SlowLines.small (hs : SlowLines P D) (a : ℕ) (h : Boards P B) :
    ∀ᶠ n in atTop, ∃ b, LineBound (P n) b ∧ a*b ≤ (P n).card := by
  obtain ⟨b,hb,ht⟩ := hs.bound
  filter_upwards [ht 2, h.size.eventually (eventually_ge_atTop (a*a))] with n hn hn'
  refine ⟨b n,hb n,?_⟩
  by_cases hc : a ≤ b n+1
  · exact (Nat.mul_le_mul hc (Nat.le_succ _)).trans (by rw [←pow_two]; exact hn.le)
  exact (Nat.mul_le_mul_left _ (show b n ≤ a by omega)).trans hn'

theorem Weak.awake_mass (e : Weak h φ ν) (hd : 0 < D) (hs : SlowLines P D)
    (hw : ∀ n, Wide (P n)) :
    (1:ℝ) / (524288 * (D:ℝ)) ≤ (ν : Measure (State B)).real (awake B) := by
  apply e.closed_lower (awake_closed B)
  filter_upwards [hs.small 144 h] with n hn
  obtain ⟨b,hb,hl⟩ := hn
  have ha : (P n).card ^ 2 ≤ 524288 * (sheet h n).awakeSites.card :=
    (sheet h n).active_mass (h.large n) hl hb (hw n)
  have hc : count (P n) ≤ D * (P n).card := by
    exact (count_le _).trans ((card_lines _).symm.le.trans (hs.count n))
  have hh : (box (P n)).card ≤ 524288 * D * (sheet h n).awakeSites.card := by
    rw [box_card]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [mul_assoc,←pow_two]
    exact (Nat.mul_le_mul_left D ha).trans_eq (by ring)
  rw [run_mass h n (awake_closed B).measurableSet]
  have hpos : (0:ℝ) < (box (P n)).card := by exact_mod_cast card_pos.mpr (box_pos h n)
  rw [div_le_div_iff₀ (by positivity) hpos,one_mul,mul_comm]
  exact_mod_cast hh

theorem Weak.several (e : Weak h φ ν) (hd : 0 < D) (hs : SlowLines P D)
    (hw : ∀ n, Wide (P n)) :
    ∃ᵐ x ∂(ν : Measure (State B)), ¬OneSpeed x := by
  by_contra hh
  have ho : ∀ᵐ x ∂(ν : Measure (State B)), OneSpeed x := by
    simpa using not_frequently.mp hh
  have hG : Large P (fun _ _ _ => True) := by intro L q; simp
  have hz : ∀ᵐ x ∂(ν : Measure (State B)), x ∉ awake B := by
    filter_upwards [e.valid, e.select hG, e.typical, ho] with x hv hsel ht hone
    obtain ⟨p,w,hr,_⟩ := hsel
    have hn (t i k : ℤ) (h : (system B).Swap x t i k) : False :=
      ht.separates t i k h (hone _ _)
    have hu : (system B).UniquePartners x := fun {t i k a} h _ => (hn t i k h).elim
    intro hx
    rcases hr.paired hu ((awake_iff hv).mp hx) with h|h
    · exact hn _ _ _ h
    · exact hn _ _ _ h
  have he := e.awake_mass hd hs hw
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    (measure_eq_zero_iff_ae_notMem.mpr hz)] at he
  exact (not_lt.mpr he) (by positivity)

end Directions.BandGap.Lift.Rank.Wild.Drawing
