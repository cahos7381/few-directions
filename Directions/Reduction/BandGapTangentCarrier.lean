module

public import Directions.Reduction.BandGapTangentReturn

/-!
# Typical pairs give exact collinear accumulation in the topological support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

open TopologicalSpace

/-- Topological support in terms of masses of open balls. -/
def live (μ : Measure ℂ) := {p | ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r)}

omit [IsProbabilityMeasure μ] in
theorem live_ae (μ : Measure ℂ) : ∀ᵐ p ∂μ, p ∈ live μ := by
  let U := {b ∈ countableBasis ℂ | μ b = 0}
  have hc : U.Countable := (countable_countableBasis ℂ).mono fun _ hb => hb.1
  have hz : μ (⋃ b ∈ U, b) = 0 := (measure_biUnion_null_iff hc).mpr fun _ hb => hb.2
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro p hp
  change ¬ ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r) at hp
  push Not at hp
  obtain ⟨r,hr,hz⟩ := hp
  obtain ⟨b,hb,hp,hs⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (Metric.ball_mem_nhds p hr)
  exact Set.mem_iUnion₂.mpr ⟨b,⟨hb,nonpos_iff_eq_zero.mp ((measure_mono hs).trans hz)⟩,hp⟩

theorem live_closed (μ : Measure ℂ) : IsClosed (live μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  change ¬ ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r) at hp
  push Not at hp
  obtain ⟨r,hr,hz⟩ := hp
  refine mem_of_superset (Metric.ball_mem_nhds p hr) ?_
  intro z hz' h
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hz')
  exact (h s hs).not_ge ((measure_mono hsub).trans hz)

theorem live_compact (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B) : IsCompact (live μ) := by
  refine (isCompact_closedBall (0:ℂ) B).of_isClosed_subset (live_closed μ) (fun p hp => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact support_diameter hl hn hdiam hp

theorem secants_ae [NullSingletonClass μ] (hk : IsCompact (live μ))
    (ho : NoReconstruction μ) :
    ∀ᵐ p ∂μ, ∀ᵐ q ∂μ, SecantLimit (live μ) p (code (q-p)) := by
  have h := recurrent_ae ho (hk.prod hk)
  have hs := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  filter_upwards [live_ae μ, Measure.ae_ae_of_ae_prod hs] with p hp hs'
  filter_upwards [live_ae μ, μ.ae_ne p, hs'] with q hq hne hr
  exact recurrent_secant (hr ⟨hq,hp⟩ hne)

end BandGap

end Directions
