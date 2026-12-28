module

public import Directions.Rigidity.OrchardBest

/-!
# One logarithmic level condition for both families of weights
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Plex Frost Canopy Fekete
variable [IsFiniteMeasure μ]

open BandGap

/-- A purely potential-theoretic condition, allowing local real parts
of holomorphic functions in the projected coordinate. -/
def SurfaceClear (μ : Measure ℂ) : Prop :=
  ∀ ρ : Measure ℂ, ρ ≤ μ+μ+μ → ∀ v : ℂ, v.im≠0 → ∀ F : ℂ → ℂ,
    (∀ x∈live ρ, AnalyticAt ℂ F (project v x)) → ∀ c : ℝ,
    ∀ᵐ x ∂ρ, U ρ v x - externalAt F v x ≠ c

omit [IsFiniteMeasure μ] in
theorem plain_clear (hc : SurfaceClear μ) : Clear μ := by
  intro ρ h v hv c
  simpa [externalAt] using hc ρ h v hv (fun _ => 0)
    (fun _ _ => analyticAt_const) c

omit [IsFiniteMeasure μ] in
theorem live_mono (h : ν ≤ μ) : live ν ⊆ live μ :=
  fun _ hx _ hr => lt_of_lt_of_le (hx _ hr) (h _)

theorem minus_log (h : Cloud atTop Q Q μ C α B) (hv : v.im≠0)
    (hν : ν ≤ ρ) (hρ : ρ ≤ μ) (x : ℂ) :
    U (ρ-ν) v x = U ρ v x - U ν v x := by
  have := isFiniteMeasure_of_le _ (hν.trans hρ)
  have hi := (HarmonicView.view_log h hv x).mono_measure hρ
  apply eq_sub_iff_add_eq.mpr
  rw [←potential_sum (hi.mono_measure Measure.sub_le) (hi.mono_measure hν),
    Measure.sub_add_cancel_of_le hν]

omit [IsFiniteMeasure μ] in
theorem lift_space (hρ : ρ ≤ μ) (hν : ν ≤ μ) :
    ρ+ν ≤ μ+μ+μ := (add_le_add hρ hν).trans (le_add_of_nonneg_right bot_le)

theorem sheet_level (h : Cloud atTop Q Q μ C α B) (hc : SurfaceClear μ)
    (hv : v.im≠0) (hF : ∀ x∈live μ, AnalyticAt ℂ F (project v x))
    (ha : Fraction μ A) (hd : Fraction μ D)
    (had : partMeasure μ A ≤ partMeasure μ D) (hn : ν ≤ partMeasure μ A)
    (c : ℝ) :
    Level (partMeasure μ A) ν v (sheet μ Λ A D F v) c := by
  let ρ := partMeasure μ D-ν
  let η := partMeasure μ A-ν
  have hr : ρ ≤ μ := Measure.sub_le.trans hd.part_le
  have he : η ≤ μ := Measure.sub_le.trans ha.part_le
  have hm : live (ρ+η) ⊆ live μ := by
    have hs : live (μ+μ) ⊆ live μ := by
      intro x hx r hr'
      have hh := hx r hr'
      rw [add_apply] at hh
      by_contra! hb
      simp [(nonpos_iff_eq_zero.mp hb)] at hh
    exact (live_mono (add_le_add hr he)).trans hs
  have ht := hc (ρ+η) (lift_space hr he) v hv F (fun x hx => hF x (hm hx))
    (c+Bearing.potential Λ v)
  have he' : η ≤ ρ+η := le_add_of_nonneg_left bot_le
  filter_upwards [ae_mono he' ht] with x hx
  have hi := HarmonicView.view_log h hv x
  rw [potential_sum (hi.mono_measure hr) (hi.mono_measure he),
    minus_log h hv (hn.trans had) hd.part_le,minus_log h hv hn ha.part_le] at hx
  unfold barrier sheet Bearing.signedField
  unfold externalAt at hx
  intro ht'
  exact hx (by linarith only [ht'])

end Orchard

end Directions
