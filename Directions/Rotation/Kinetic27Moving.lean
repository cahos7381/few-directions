module

public import Directions.Rotation.Kinetic27Lower
public import Directions.Rotation.Kinetic27Slice

/-!
# Moving the transverse slice to zero intercept
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} {γ Λ η : Measure ℝ} {s a c R : ℝ} {b : ℝ → ℝ}

theorem lowered_bound (hp : HorizontalBound ρ R) (a : ℝ) : HorizontalBound (lowered ρ a) R := by
  unfold HorizontalBound lowered
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  exact hp

theorem lowered_weight (ρ : Measure Plane) (s a c : ℝ) {X : Set ℝ} (hx : MeasurableSet X) :
    weight (lowered ρ a) s c X = weight ρ s (a+c) X := by
  rw [weight,lowered,map_measureReal_apply (by fun_prop)
    ((below_meas _ _).inter (measurable_fst hx))]
  apply measureReal_congr
  filter_upwards with p
  change (p.2 - a - s*p.1 ≤ c ∧ p.1 ∈ X) ↔ (p.2 - s*p.1 ≤ a+c ∧ p.1 ∈ X)
  exact and_congr_left (fun _ => by constructor <;> intro h <;> linarith)

variable [IsFiniteMeasure ρ]

theorem lowered_slice (hs : OrdinarySlice ρ s a η) :
    OrdinarySlice (lowered ρ a) s 0 η := by
  intro X hx
  have he : vertical (lowered ρ a) s 0 X = vertical ρ s a X := by
    funext t
    rw [vertical_secant hx.meas,vertical_secant hx.meas,
      lowered_weight _ _ _ _ hx.meas,lowered_weight _ _ _ _ hx.meas,zero_add,add_zero]
  exact (density_along hx.meas).mpr (show
    Tendsto (vertical (lowered ρ a) s 0 X) (𝓝[≠] 0) (𝓝 (η.real X)) from by
      rw [he]; exact (density_along hx.meas).mp (hs X hx))

omit [IsFiniteMeasure ρ] in
theorem Setting.lowered_screen (h : Setting ρ Λ γ R) : PlaneScreen ρ Λ := by
  simpa only [lowered_zero] using h.screen 0

omit [IsFiniteMeasure ρ] in
theorem Setting.lowered_observe (h : Setting ρ Λ γ R) : ObservationBound ρ Λ := by
  simpa only [lowered_zero] using h.observe 0

variable [IsFiniteMeasure Λ]

theorem Setting.moving_velocity (h : Setting ρ Λ γ R) (hg : Volterra.GoodSlope Λ s)
    (hd : HasDerivAt b (deriv b s) s) (ha : RowDerivatives ρ b s)
    (hq : ∃ q : ℝ, q ≠ -deriv b s ∧ FastAt ρ b s q) :
    ∃ η : Measure ℝ, IsFiniteMeasure η ∧ OrdinarySlice ρ s (b s) η ∧
      ∃ c : ℝ, (69880/45961) * value η c ≤ lineDensity Λ s := by
  obtain ⟨q,hq,hf⟩ := hq
  have ht := hf.twins h.horiz h.nonneg hd hq
  have hw := ht.thin h.lowered_observe h.lowered_screen hg.1
  obtain ⟨η,ht',hn,hs⟩ := moving_slice hd ha h.horiz hw
  obtain ⟨c,_,hc⟩ := hg.velocity h.nonneg (lowered_bound h.horiz (b s)) (h.screen _)
    (h.observe _) (h.tests _) (lowered_slice hs) (ht.positive hs)
  exact ⟨η,ht',hs,c,hc⟩

end Directions.Kinetic
