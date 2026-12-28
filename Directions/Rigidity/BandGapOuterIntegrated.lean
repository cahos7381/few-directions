module

public import Directions.Rigidity.BandGapOuterMajor

/-!
# The integrated window estimate loses only the mass of a shrinking outer shell
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {γ β ν : Measure ℝ} {v w r s t u c d D ε K : ℝ}
variable {G : Set ℝ} {R H : ℝ → ℝ}


theorem gap_integral_bound [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hd : 0 < D)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hx : GapEstimate β γ G c K ε D) :
    ENNReal.ofReal (2*(c*D)) * β Set.univ ≤
      ENNReal.ofReal (2*K*D) * (ENNReal.ofReal 2 * γ (outerShell G D)) +
      ENNReal.ofReal ε * (ENNReal.ofReal (2*D) * γ Set.univ) := by
  have hm : Measurable (fun v => γ (closedBall v D)) := by
    simp_rw [← box_mass_const]
    exact box_mass_measurable γ measurable_const measurable_const
  have hb' := lintegral_mono_ae (gap_majorize hg hn hz hb hc hd hk he hx)
  rw [const_window_integral,lintegral_add_left
    (f:=fun a => ENNReal.ofReal (2*K*D) * gapMass γ G D a)
    (measurable_const.mul (gap_mass_measurable γ G D)),
    lintegral_const_mul _ (gap_mass_measurable γ G D),lintegral_const_mul _ hm,
    const_window_integral] at hb'
  exact hb'.trans (add_le_add_left (mul_le_mul_right (gap_mass_integral γ G D) _) _)

theorem gap_real_bound [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hc' : 0 < c) (hd : 0 < D)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hx : GapEstimate β γ G c K ε D) :
    c * β.real Set.univ ≤ 2*K * γ.real (outerShell G D) + ε * γ.real Set.univ := by
  have hi := ENNReal.toReal_mono (by finiteness) (gap_integral_bound hg hn hz hb hc hd hk he hx)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hi
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(c*D)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*K*D),ENNReal.toReal_ofReal he,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*D),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
  unfold Measure.real
  linarith

end BandGap

end Directions
