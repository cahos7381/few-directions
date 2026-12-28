module

public import Directions.Rotation.Kinetic27Plane

/-!
# Observation bounds from the two signs of a half-plane change
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {ρ : Measure Plane} {σ : Measure ℝ} {s t b c : ℝ} {p q : Plane}

/-- Elements lost and gained when the slope increases lie on opposite sides
of the intersection of the two lines. -/
theorem lost_coord (hst : s < t) (hp : p ∈ below s b \ below t c) :
    p.1 < (b-c)/(t-s) := by
  rw [lt_div_iff₀ (sub_pos.mpr hst)]
  have h₁ := below_iff p |>.mp hp.1
  have h₂ := lt_of_not_ge (mt (below_iff p).mpr hp.2)
  linarith only [h₁,h₂]

theorem gained_coord (hst : s < t) (hp : p ∈ below t c \ below s b) :
    (b-c)/(t-s) < p.1 := by
  rw [div_lt_iff₀ (sub_pos.mpr hst)]
  have h₁ := below_iff p |>.mp hp.1
  have h₂ := lt_of_not_ge (mt (below_iff p).mpr hp.2)
  linarith only [h₁,h₂]

theorem change_observed (hst : s < t) (hp : p ∈ below s b \ below t c)
    (hq : q ∈ below t c \ below s b) : q ∈ observed p (Ioc s t) := by
  have h₁ := below_iff p |>.mp hp.1
  have h₂ := lt_of_not_ge (mt (below_iff p).mpr hp.2)
  have h₃ := below_iff q |>.mp hq.1
  have h₄ := lt_of_not_ge (mt (below_iff q).mpr hq.2)
  have h := (lost_coord hst hp).trans (gained_coord hst hq)
  refine ⟨h.ne',?_,?_⟩
  · rw [slopeOf,lt_div_iff₀ (sub_pos.mpr h)]
    linarith only [h₁,h₄]
  rw [slopeOf,div_le_iff₀ (sub_pos.mpr h)]
  linarith only [h₂,h₃]

theorem change_observed_same (hp : p ∈ below s b \ below s c)
    (hq : q ∈ below s c \ below s b) : False := by
  have h₁ := below_iff p |>.mp hp.1
  have h₂ := lt_of_not_ge (mt (below_iff p).mpr hp.2)
  have h₃ := below_iff q |>.mp hq.1
  have h₄ := lt_of_not_ge (mt (below_iff q).mpr hq.2)
  linarith only [h₁,h₂,h₃,h₄]

variable [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

theorem turn_bound (ho : ObservationBound ρ σ) (hst : s ≤ t) (b c : ℝ) :
    turn ρ s b t c ≤ |level ρ t c-level ρ s b| + 2*(lineCDF σ t-lineCDF σ s) := by
  rw [turn_split,level_change,← lineCDF_Ioc hst]
  rcases le_or_gt (ρ.real (below s b \ below t c)) 0 with h|h
  · linarith only [h,le_abs_self (ρ.real (below t c \ below s b)-ρ.real (below s b \ below t c)),
      show 0 ≤ σ.real (Ioc s t) from measureReal_nonneg]
  obtain ⟨p,hp,hc⟩ := ho.exists_in h
  have hu : below t c \ below s b ⊆ observed p (Ioc s t) := by
    intro q hq
    rcases hst.eq_or_lt with he|he
    · subst t
      exact (change_observed_same hp hq).elim
    exact change_observed he hp hq
  have hq := (measureReal_mono (μ := ρ) hu).trans (hc _ measurableSet_Ioc)
  linarith only [hq,neg_le_abs (ρ.real (below t c \ below s b)-ρ.real (below s b \ below t c))]

theorem turn_same (ho : ObservationBound ρ σ) (s b c : ℝ) :
    turn ρ s b s c = |level ρ s c-level ρ s b| := by
  have h := turn_bound ho (le_refl s) b c
  rw [sub_self,mul_zero,add_zero] at h
  exact le_antisymm h ((level_diff ρ s c s b).trans_eq (turn_symm ρ s c s b))

theorem turn_absolute (ho : ObservationBound ρ σ) (s b t c : ℝ) :
    turn ρ s b t c ≤ |level ρ t c-level ρ s b| + 2*|lineCDF σ t-lineCDF σ s| := by
  rcases le_total s t with hs|hs
  · rw [abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono σ hs))]
    exact turn_bound ho hs b c
  rw [turn_symm,abs_sub_comm,abs_sub_comm (lineCDF σ t),
    abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono σ hs))]
  exact turn_bound ho hs c b

end Directions.Kinetic
