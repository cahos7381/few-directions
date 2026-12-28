module

public import Directions.Rigidity.Mantle27Admissible

/-!
# Simultaneously realizing all retained cuts on a fixed triple of masks
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L B H K ε r : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ}
variable {σ : Measure ℝ} [IsFiniteMeasure σ] {M a : ℝ} {U V : Set ℝ}

structure ChartDomain (B K H R a : ℝ) (U V : Set ℝ) : Prop where
  positive : 0 < H
  radius : H < R
  disks : B*K+B < H
  bound : ∀ s ∈ V, |s| ≤ K
  interior : IsOpen U
  compact : IsCompact V
  size : 0 < a
  margin : ∀ x ∈ U, Metric.closedBall x a ⊆ V

theorem ChartDomain.inside (h : ChartDomain B K H R a U V) (hs : s ∈ U) : |s| ≤ K :=
  h.bound s (h.margin s hs (Metric.mem_closedBall_self h.size.le))

theorem MaskPencil.retained (hh : MaskPencil μ σ S T D r H R U a)
    (hp : PointLaw μ B) (hm : PlaneLogBound μ M) (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hD : MeasurableSet D)
    (ha : S ∪ T ⊆ D) (hr : r ∈ Icc (0:ℝ) 1) (hc : ChartDomain B K H R a U V) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 W, AngularData μ s C 𝒜 W →
      RetainedCut μ s (rowPair μ C W) (σ.rnDeriv volume s).toReal r S T D := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := S ∪ T)) with h₀|h₀
  · filter_upwards [boxData_ae σ] with s hs _ C 𝒜 W hw
    exact retainedCut_empty (hw.form hv hs) hS hT hD h₀.symm
  let A := S ∪ T
  have hA : MeasurableSet A := hS.union hT
  obtain ⟨J,hJ,_,hproj⟩ := mask_projection_family (hc.positive.trans hc.radius)
    (μ.real (D \ A) + 2*(1-r)*μ.real A)
  choose G hG using fun p => fieldVersion_exists p hc.positive hc.radius
  have hcut : ∀ᵐ s : ℝ, ∀ p ∈ J, s ∈ U → ∀ C 𝒜 W, AngularData μ s C 𝒜 W →
      RealCut μ (mark A) (mark D) (r*μ.real A) (G p) s (rowPair μ C W)
        (cutBudget μ (rowPair μ C W) (σ.rnDeriv volume s).toReal r S T) := by
    apply (ae_ball_iff hJ).mpr
    intro p _
    exact pencil_charged_cut hp hv hS hT (fraction_mark hD) (capped_constant μ hA hr)
      (hG p).global ((hG p).quiet hp.positive hc.bound hc.disks)
      hc.interior hc.compact hc.size hc.margin (hh h₀ p (G p) (hG p))
  filter_upwards [hcut,boxData_ae σ] with s hs hσ hu C 𝒜 W hw ε he hn
  have hk := hc.inside hu
  have hl : LogBound (coordMask μ s D) _ := (hm.projection hp hv hσ).mono
    (Measure.map_mono (Measure.restrict_le_self (μ := μ) (s := D)) (realCoord_continuous s).measurable)
  have heq := coordMask_split (μ := μ) (s := s) hA ha
  have hbound := coordMask_bound hp hk D
  rw [← heq] at hl hbound hn
  have hmass : (coordMask μ s (D \ A)).real univ + 2*(1-r)*(coordMask μ s A).real univ =
      μ.real (D \ A) + 2*(1-r)*μ.real A := by rw [coordMask_size,coordMask_size]
  obtain ⟨p,hp',ht⟩ := hproj (coordMask μ s (D \ A)) (coordMask μ s A)
    _ _ r ε (hc.disks.trans hc.radius) hbound hl hr hmass he hn
  rw [heq] at hl
  exact (hs p hp' hu C 𝒜 W hw).adjust hA hD ha hr (hw.form hv hσ)
    (real_surface hp hA hD (hG p).global (hp.real_log hv hσ)) hl
    ((hG p).fit hp hk hc.disks hc.radius A) ht

end Directions.Mantle
