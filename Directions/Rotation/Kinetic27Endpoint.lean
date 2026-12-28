module

public import Directions.Rotation.Kinetic27Turn

/-!
# Endpoint estimates near the vertical direction
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {ρ : Measure Plane} {σ : Measure ℝ} {s t b c : ℝ} {p q : Plane}

theorem outside_observed (hp : p ∈ below s b ∩ below t c)
    (hq : q ∈ (below s b ∪ below t c)ᶜ) (hx : q.1 ≠ p.1) :
    q ∈ observed p (Ioc s t)ᶜ := by
  have h₁ := below_iff p |>.mp hp.1
  have h₂ := below_iff p |>.mp hp.2
  have h₃ : b < q.2 - s*q.1 := lt_of_not_ge fun h => hq (.inl ((below_iff q).mpr h))
  have h₄ : c < q.2 - t*q.1 := lt_of_not_ge fun h => hq (.inr ((below_iff q).mpr h))
  refine ⟨hx,?_⟩
  rintro ⟨hs,ht⟩
  rcases lt_or_gt_of_ne hx with h|h
  · rw [slopeOf,lt_div_iff_of_neg (sub_neg.mpr h)] at hs
    linarith only [h₁,h₃,hs]
  rw [slopeOf,div_le_iff₀ (sub_pos.mpr h)] at ht
  linarith only [h₂,h₄,ht]

theorem endpoints_algebra [IsProbabilityMeasure ρ] {A B : Set Plane} (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    ρ.real (symmDiff A B) + ρ.real (A ∩ B) + ρ.real (A ∪ B)ᶜ = 1 ∧
      ρ.real A + ρ.real B - 1 = ρ.real (A ∩ B) - ρ.real (A ∪ B)ᶜ := by
  have h₁ := measureReal_sdiff_add_inter (μ := ρ) (s := A) hb
  have h₂ := measureReal_sdiff_add_inter (μ := ρ) (s := B) ha
  rw [inter_comm] at h₂
  have h₃ := measureReal_union_add_inter (μ := ρ) (s := A) hb
  rw [measureReal_symmDiff_eq ha hb,measureReal_compl (ha.union hb),probReal_univ]
  constructor <;> linarith only [h₁,h₂,h₃]

/-- Sets of nearly complementary ranks near the two ends of the real slope
chart have nearly maximal symmetric difference. -/
theorem endpoints [IsProbabilityMeasure ρ] [IsFiniteMeasure σ] (ho : ObservationBound ρ σ)
    (hx : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0) (s b t c : ℝ) :
    1 ≤ turn ρ s b t c + |level ρ s b + level ρ t c - 1| + 2*σ.real (Ioc s t)ᶜ := by
  obtain ⟨h₁,h₂⟩ := endpoints_algebra (ρ := ρ) (below_meas s b) (below_meas t c)
  unfold turn level
  rw [h₂]
  let A := below s b ∩ below t c
  let B := (below s b ∪ below t c)ᶜ
  rcases le_or_gt (ρ.real A) 0 with h|h
  · linarith only [h₁,h,neg_le_abs (ρ.real A-ρ.real B),
      show 0 ≤ σ.real (Ioc s t)ᶜ from measureReal_nonneg]
  obtain ⟨p,hp,hc⟩ := ho.exists_in h
  have hu : B ⊆ observed p (Ioc s t)ᶜ ∪ (Prod.fst ⁻¹' {p.1}) := by
    intro q hq
    by_cases he : q.1 = p.1
    · exact .inr he
    exact .inl (outside_observed hp hq he)
  have h₃ : ρ.real B ≤ σ.real (Ioc s t)ᶜ := by
    apply (measureReal_mono hu).trans
    apply (measureReal_union_le _ _).trans
    rw [show ρ.real (Prod.fst ⁻¹' {p.1}) = 0 from (measureReal_eq_zero_iff).mpr (hx _),add_zero]
    exact hc _ measurableSet_Ioc.compl
  linarith only [h₁,h₃,le_abs_self (ρ.real A-ρ.real B)]

end Directions.Kinetic
