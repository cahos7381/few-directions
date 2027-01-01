/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScaleEstimates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

/-- For all sufficiently large nonzero labels there are markers with
essentially one common velocity whose ranks track that drift. -/
def Near (x : State B) (ε : ℝ) (N : ℕ) (i : ℤ) : Prop :=
  |velocity x i-velocity x 0| ≤ ε ∧
   ∀ j : ℤ, N ≤ j.natAbs →
    |((system B).rank x j i:ℝ)-i+j*velocity x 0| ≤ ε*|(j:ℝ)|

structure Anchored (x : State B) : Prop extends Normal x where
  roots : ∀ j, Normal ((system B).root x j 0)
  near : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    Fills (Near x ε N) ∧ Fills (fun i => Near x ε N (-i))

theorem Normal.filling (h : Normal x) (hw : Rank.Windows h.diagram (X x) ((system B).speed x))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, Fills (Near x ε N) ∧ Fills (fun i => Near x ε N (-i)) := by
  obtain ⟨a,hc⟩ := h.growth
  have ha := hc.positive
  have hb := hc.clock
  let δ := min ε (a*ε/clockSpeed (clockData x))
  obtain ⟨N,hw₁,hw₂⟩ := hw 0 δ (by unfold δ; positivity)
  have small (i : ℤ) (hi : Rank.Site h.diagram (X x) (X x 0) ((system B).speed x 0) δ N i) :
      Near x ε N i := by
    constructor
    · have ht := (le_div_iff₀ hb).mp (hi.1.trans (min_le_right ..))
      apply le_of_mul_le_mul_left _ ha
      rw [←abs_of_pos ha,←abs_mul]
      simp only [velocity,neg_sub_neg,←hc.horizontal,abs_mul,abs_of_pos hb,abs_of_pos ha]
      rwa [mul_comm _ (clockSpeed (clockData x))] at ht
    intro j hj
    have hh := (hi.2 j hj).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (abs_nonneg _))
    simp only [velocity,mul_neg,←sub_eq_add_neg]
    exact hh
  exact ⟨N,hw₁.mono small,hw₂.mono fun _ => small _⟩

theorem anchored [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) :
    ∀ᵐ x ∂μ, Anchored x := by
  by_cases hn : μ = 0
  · simp [hn]
  let : NeZero μ := ⟨hn⟩
  obtain ⟨D,hd,he⟩ := mark_law h hi
  have hc := calibrated h hi
  have hr : ∀ᵐ x ∂μ, ∀ j, Normal ((system B).root x j 0) :=
    ae_all_iff.mpr fun j => (h.root j 0).quasiMeasurePreserving.ae hc
  filter_upwards [hc,hr,hd.windows,he] with x hx hs hw he
  obtain ⟨_,hh⟩ := he
  rw [hh] at hw
  exact ⟨hx,hs,hx.filling (hw _ hx.physical.drifts)⟩

namespace Anchored

/-- Uniform comparison on any fixed time slice. -/
theorem fixed (h : Anchored x) (j : ℤ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℤ,
      |((system B).rank x j i:ℝ)| ≤ C*n ∨ |current x j i| ≤ C*n →
      |((system B).rank x j i:ℝ)-current x j i| ≤ ε*n := by
  obtain ⟨k,hk⟩ : ∃ k, (system B).rank x j k = 0 := (h.diagram.bij j).2 0
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [((h.roots j).position_growth.uniform (C+ε/2) (half_pos he)),
    (hd.const_mul_atTop (half_pos he)).eventually (eventually_ge_atTop |current x j k|)]
    with n hn hm i hi
  have ht := h.position_root (h.roots j) i k
  simp only [hk,sub_zero,position_zero] at ht
  specialize hn ((system B).rank x j i)
  rw [ht] at hn
  have hu := hn (by
    rcases hi with hi|hi
    · left; linarith [abs_nonneg (current x j k)]
    right; linarith [abs_sub (current x j i) (current x j k)])
  rw [abs_sub_comm] at hu
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hu,abs_le.mp hm])

end Anchored
end Drawing
end Directions.BandGap.Lift.Rank.Wild
