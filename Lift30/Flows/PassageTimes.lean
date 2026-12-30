/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageHorizon

/-!
# Reading a tagged particle's encounters by a real-time horizon
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank
open _root_.Lift30.Second (profile_times profile_positions profile_monotone)
variable {p : Profile} {i j : ℤ} {n : ℕ}


theorem ratio_inside {d r : ℝ} (h : 0 < tent (d*r) d) : d ≠ 0 ∧ 0 < r ∧ r < 1 := by
  rw [tent_pos,Set.mem_Ioo] at h
  rcases lt_trichotomy d 0 with hd|hd|hd
  · rw [min_eq_right hd.le,max_eq_left hd.le] at h
    exact ⟨hd.ne,by nlinarith [h.2],by nlinarith [h.1]⟩
  · subst d
    simp at h
  rw [min_eq_left hd.le,max_eq_right hd.le] at h
  exact ⟨hd.ne',by nlinarith [h.1],by nlinarith [h.2]⟩

theorem ratio_closed (d : ℝ) {r : ℝ} (hp : 0 ≤ r) (hq : r ≤ 1) :
    0 ≤ tent (d*r) d := by
  rw [tent_nonneg,Set.mem_Icc]
  rcases le_total 0 d with hd|hd
  · rw [min_eq_left hd,max_eq_right hd]
    exact ⟨mul_nonneg hd hp,mul_le_of_le_one_right hd hq⟩
  rw [min_eq_right hd,max_eq_left hd]
  constructor <;> nlinarith

theorem between (h : p.Normal) (hn : 0 < p.T n) (i : ℤ) :
    (0 < tent (p.U i/p.T n) (p.V i-p.V 0) → occursAt p n i) ∧
    (occursAt p n i → 0 ≤ tent (p.U i/p.T n) (p.V i-p.V 0)) := by
  rw [position_ratio]
  have hm := profile_monotone h
  constructor
  · intro hs
    obtain ⟨hd,hp,hq⟩ := ratio_inside hs
    refine ⟨fun he => hd (by rw [he,sub_self]),?_,?_⟩
    · by_contra! hh
      have hl := hm hh.le
      rw [time_zero] at hl
      exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hl hn.le)
    by_contra! hh
    exact hq.not_ge ((le_div_iff₀ hn).mpr (by rw [one_mul];exact hm hh))
  rintro ⟨_,h₁,h₂⟩
  apply ratio_closed
  · have hl := hm h₁
    rw [time_zero] at hl
    exact div_nonneg hl hn.le
  exact (div_le_iff₀ hn).mpr (by rw [one_mul];exact hm h₂.le)

theorem window_limit {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν]
    {Y : ℤ → K} {v g : C(K,ℝ)} (h : p.Normal) (hY : RowLaw Y ν)
    (hv : ∀ y, |v y| ≤ 1) (he : ∀ i, v (Y i) = p.V i)
    (hg : ∀ y, |g y| ≤ 1) (hp : ∀ y, 0 ≤ g y) :
    Tendsto (fun n => (∑ i ∈ _root_.Lift30.Row.axis (2*n),
      if occursAt p n i then g (Y i) else 0)/(n:ℝ)) atTop
      (𝓝 (∫ y, |v y-p.V 0| * g y ∂ν)) := by
  have h₀ := hv (Y 0)
  rw [he] at h₀
  refine band_limit hY (positions h) hv h₀ hg hp ?_
  filter_upwards [time_pos h] with n hn i
  rw [he]
  exact between h hn i

end Directions.BandGap.Lift.Passage
