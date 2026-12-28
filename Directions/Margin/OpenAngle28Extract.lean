module

public import Directions.Margin.OpenAngle28Chart

/-!
# Arbitrary finite caps for the direction and active slope laws
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.OpenAngle28

open BandGap Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {γ : Measure ℝ} {p : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem extract_upper
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : Upper Q c)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ) (γ : Measure ℝ),
      StrictMono φ ∧ DirectionLimit (Q ∘ φ) Λ ∧ IsFiniteMeasure Λ ∧ Λ.real Set.univ ≤ c ∧
      (∀ p, Accumulates (Q ∘ φ) p → visible μ p ≤ Λ) ∧
      IsFiniteMeasure γ ∧ γ.real Set.univ ≤ c ∧ (∀ p ∈ live μ, μ.map (slope p) ≤ γ) ∧
      γ ≪ volume ∧ pairSlopes μ ≪ volume ∧ ObservationBound (centered μ 0) γ := by
  obtain ⟨φ,Λ,hφ,hΛ,hf,hc,hu⟩ := compact hs hm
  have hNE (i) := card_pos.mp (hp i)
  have ht : EmpiricalLimit (Q ∘ φ) μ := fun f hf => (he f hf).comp hφ.tendsto_atTop
  have hN (i) : ((Q ∘ φ) i).Nonempty := hNE (φ i)
  have ho (p) (hp : Accumulates (Q ∘ φ) p) : visible μ p ≤ Λ :=
    visible_le (fun i => hg (φ i)) hN (fun i => hb (φ i)) ht hΛ hp
  have hv (p) (hp : p ∈ live μ) := ho p (live_accumulates hN ht hp)
  have hf' := isFiniteMeasure_of_le Λ (active_le (μ:=μ))
  let γ := activeSlopes μ Λ
  have hγ : IsFiniteMeasure γ := by unfold γ activeSlopes;infer_instance
  have hd : NullSingletonClass γ := diffuse_chart hu hl
  have hmass : γ.real Set.univ ≤ c := by
    unfold γ activeSlopes
    rw [Measure.real,Measure.map_apply chart_measurable
      MeasurableSet.univ,Set.preimage_univ]
    exact (active_mass hv).2.trans hc
  have h₁ (p) (hp : p ∈ live μ) : μ.map (slope p) ≤ γ := by
    rw [← visible_chart]
    exact Measure.map_mono (active_visibility hv p hp) chart_measurable
  have h₂ : pairSlopes μ ≤ γ := by
    rw [← pair_chart]
    exact Measure.map_mono (active_pair hv) chart_measurable
  have h₃ : γ ≪ pairSlopes μ := by
    rw [← pair_chart]
    exact (active_ac μ Λ).map chart_measurable
  have ha := ac_slopes (x_diffuse_of_ray_null hl) hn (Tint.bounded hNE hb he) h₁ h₃ h₂
  exact ⟨φ,Λ,γ,hφ,hΛ,hf,hc,ho,hγ,hmass,h₁,ha,
    (Measure.absolutelyContinuous_of_le h₂).trans ha,observed h₁ 0⟩

theorem extract
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : ∀ i, ((lines (Q i)).card : ℝ) ≤ c * (Q i).card)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ) (γ : Measure ℝ),
      StrictMono φ ∧ DirectionLimit (Q ∘ φ) Λ ∧ IsFiniteMeasure Λ ∧ Λ.real Set.univ ≤ c ∧
      (∀ p, Accumulates (Q ∘ φ) p → visible μ p ≤ Λ) ∧
      IsFiniteMeasure γ ∧ γ.real Set.univ ≤ c ∧ (∀ p ∈ live μ, μ.map (slope p) ≤ γ) ∧
      γ ≪ volume ∧ pairSlopes μ ≪ volume ∧ ObservationBound (centered μ 0) γ :=
  extract_upper hg hp hs hb (upper hm) he hl hn

end Directions.OpenAngle28
