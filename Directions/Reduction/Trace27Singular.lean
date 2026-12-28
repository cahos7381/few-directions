module

public import Directions.Reduction.Trace27AreaField

/-!
# Infinite strip density on the singular part of a scalar projection
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Metric
open scoped Topology

variable {η : Measure ℝ} {b C m : ℝ}

def InfiniteRate (η : Measure ℝ) (b : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ h : ℝ in 𝓝[>] 0, C < densityWindow η b 1 h

theorem ball_in_segment (b : ℝ) {h : ℝ} (hh : 0 < h) :
    closedBall b ((1/2)*h) ⊆ Ioc (b-h) (b+h) := by
  rw [Real.closedBall_eq_Icc]
  intro t ht
  exact ⟨by linarith only [ht.1,hh],by linarith only [ht.2,hh]⟩

theorem infinite_rate_ae (η : Measure ℝ) [IsFiniteMeasure η] :
    ∀ᵐ b ∂η.singularPart volume, InfiniteRate η b := by
  let ξ := η.singularPart volume
  have hz : (volume : Measure ℝ).rnDeriv ξ =ᵐ[ξ] 0 :=
    (Measure.rnDeriv_eq_zero _ _).mpr (η.mutuallySingular_singularPart volume).symm
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume ξ,hz] with b hb he
  rw [he] at hb
  change Tendsto _ _ (𝓝 (0:ENNReal)) at hb
  intro C hc
  let a := (2*C)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ht := (hb.comp (pos_magnify (show (0:ℝ) < 1/2 by norm_num))).eventually
    (eventually_lt_nhds (ENNReal.ofReal_pos.mpr ha))
  filter_upwards [ht,eventually_mem_nhdsWithin] with h hh hp
  change 0 < h at hp
  let V := closedBall b ((1/2)*h)
  have hv : volume V = ENNReal.ofReal h := by
    rw [show V = _ from rfl,Real.volume_closedBall]
    congr 1
    ring
  change volume V / ξ V < ENNReal.ofReal a at hh
  rw [hv,ENNReal.div_lt_iff (Or.inr (ENNReal.ofReal_pos.mpr hp).ne')
    (Or.inl (measure_lt_top _ _).ne)] at hh
  have hi := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal ha.le] at hi
  have hm : (ξ V).toReal ≤ η.real (Ioc (b-h) (b+h)) :=
    ENNReal.toReal_mono (measure_lt_top _ _).ne
      ((η.singularPart_le volume V).trans (measure_mono (ball_in_segment b hp)))
  rw [densityWindow,one_mul,lt_div_iff₀ (by positivity)]
  unfold a at hi
  rw [inv_mul_eq_div,lt_div_iff₀ (by positivity)] at hi
  linarith only [hi,hm]

theorem InfiniteRate.not_density [IsFiniteMeasure η] (hu : InfiniteRate η b)
    (hd : DensityAt η b m) : False := by
  have h : (1:ℝ)*m < |m|+1 := by linarith only [le_abs_self m]
  obtain ⟨_,h₁,h₂⟩ := ((hu _ (show 0 < |m|+1 by positivity)).and
    ((density_center hd zero_lt_one).eventually (eventually_lt_nhds h))).exists
  exact h₁.not_ge h₂.le

end CutKernel

end Trace
end Directions
