module

public import Directions.Reduction.BandGapTangentLines
public import Directions.Reduction.JamisonWeighted

/-!
# Uniformly small test neighborhoods near a single point of zero mass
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

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem tent_point {p : ℂ} (hp : μ {p} = 0) :
    Tendsto (fun n => ∫ z, tent p n z ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero ℂ ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (tent_cont p n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (tent_range p n z).1]
    exact (tent_range p n z).2
  have ha : ∀ᵐ z ∂μ, z ≠ p := by rw [ae_iff]; simpa using hp
  filter_upwards [ha] with z hz
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have h := (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_ge_atTop 1)
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [h] with n hn
  exact (max_eq_left (sub_nonpos.mpr hn)).symm

variable {p : ℂ} {x : ℕ → ℂ} {R : ℕ → ℝ} {ε : ℝ}

theorem no_local_failure (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hx : Tendsto x atTop (𝓝 p)) (hr : Tendsto R atTop (𝓝 0)) (he : 0 < ε) (hm : μ {p} = 0)
    (hb : ∀ i, (((P i).filter (fun z => R i ≤ ‖z-x i‖)).card : ℝ) < (1-ε) * (P i).card) :
    False := by
  obtain ⟨n, hn⟩ := ((tent_point hm).eventually_lt_const
    (show 0 < ε / 2 by positivity)).exists
  have h := (real_empirical_limit hl _ (tent_cont p n)).eventually_lt_const hn
  have hzero : Tendsto (fun i => (n:ℝ) * (‖p-x i‖ + R i)) atTop (𝓝 0) := by
    simpa using (((hx.const_sub p).norm.add hr).const_mul (n:ℝ))
  obtain ⟨i, hi, hi'⟩ := (h.and (hzero.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  exact (tent_count (hp i) hi'.le (hb i)).not_ge hi.le

end BandGap

end Directions
