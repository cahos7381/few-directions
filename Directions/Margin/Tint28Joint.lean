module

public import Directions.Margin.Tint28Circle

/-!
# Approximate both ends of a chord in the same direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}
open MeasureTheory Filter
open scoped Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {Q : ℕ → Finset ℂ}


def left (e : ℂ × ℂ) := (e.1,code (e.1-e.2))
def right (e : ℂ × ℂ) := (e.2,code (e.1-e.2))

theorem left_measurable : Measurable left :=
  measurable_fst.prodMk (code_measurable.comp (measurable_fst.sub measurable_snd))

theorem right_measurable : Measurable right :=
  measurable_snd.prodMk (code_measurable.comp (measurable_fst.sub measurable_snd))

theorem corr_measurable (hz : Measurable Z) : Measurable (corr Z) := by
  change Measurable (fun p => (Z (left p) * conj (Z (right p))).re)
  have ha := hz.comp left_measurable
  have hb := hz.comp right_measurable
  exact continuous_re.measurable.comp (ha.mul (continuous_conj.measurable.comp hb))

theorem corr_integrable (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    Integrable (corr Z) (μ.prod μ) :=
  Integrable.of_bound (corr_measurable hz).aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact phase_norm hu _)

theorem simultaneous (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    ∃ G : ℕ → (ℂ × ℂ → ℂ), (∀ n, Continuous (G n)) ∧ (∀ n w, ‖G n w‖ = 1) ∧
      ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => corr (G n) p) atTop (𝓝 (corr Z p)) := by
  let ν := μ.prod μ
  obtain ⟨G,hc,hg,h⟩ := unit_dense (ν.map left + ν.map right) hu hz
  obtain ⟨ha,hb⟩ := ae_add_measure_iff.mp h
  refine ⟨G,hc,hg,?_⟩
  filter_upwards [ae_of_ae_map left_measurable.aemeasurable ha,
    ae_of_ae_map right_measurable.aemeasurable hb] with p hp hq
  exact (hp.mul hq.conj).re

end BandGap.Tint

end Directions
