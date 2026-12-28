module

public import Directions.Rigidity.BandGapProjectionGood

/-!
# The cost of approximate partners is linear in their excess mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


def extraPairs (K : Set ℂ) (a e v D : ℝ) :=
  {w : ℂ × ℂ | w.1 ∈ partnerExtra K a e D ∧ slope w.1 w.2 ∈ closedBall v D}

theorem extra_pairs_measurable (hK : IsCompact K) (a e v D : ℝ) :
    MeasurableSet (extraPairs K a e v D) :=
  (measurable_fst (partner_extra_measurable hK a e D)).inter
    (slope_joint_measurable measurableSet_closedBall)

theorem extra_pairs_mass [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (hs : μ.real (partnerExtra K a e D) ≤ ε) (v : ℝ) :
    (μ.prod μ).real (extraPairs K a e v D) ≤ ε * window γ v D := by
  have he : (μ.prod μ) (extraPairs K a e v D) ≤
      γ (closedBall v D) * μ (partnerExtra K a e D) := by
    rw [Measure.prod_apply (extra_pairs_measurable hK a e v D),← setLIntegral_const,
      ← lintegral_indicator (partner_extra_measurable hK a e D)]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ partnerExtra K a e D
    · rw [Set.indicator_of_mem hp]
      have hh := hv p hp.1.1 (closedBall v D)
      rw [Measure.map_apply (slope_measurable p) measurableSet_closedBall] at hh
      refine le_trans (measure_mono ?_) hh
      exact fun _ hx => hx.2
    rw [Set.indicator_of_notMem hp]
    have hz : Prod.mk p ⁻¹' extraPairs K a e v D = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hp hx.1
    rw [hz,measure_empty]
  have hi := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul,mul_comm,Real.closedBall_eq_Icc] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hs measureReal_nonneg)

end BandGap

end Directions
