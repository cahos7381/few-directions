module

public import Directions.Rigidity.Trace27EntropyPoint

/-!
# An integral bound on the signed mixed derivative from local grid estimates
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

theorem entropy_Q_norm (hz : z ∈ Q R) : ‖z‖ ≤ 2*R :=
  (norm_le_abs_re_add_abs_im z).trans ((add_le_add hz.1 hz.2).trans_eq (two_mul _).symm)

theorem entropy_Q_compact (R : ℝ) : IsCompact (Q R) := by
  apply (isCompact_closedBall (0:ℂ) (2*R)).of_isClosed_subset
  · exact (isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)
  exact fun z hz => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact entropy_Q_norm hz)

theorem entropy_integrable (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Q R) :=
  hf.continuousOn.integrableOn_compact (entropy_Q_compact R)

theorem entropy_corner_range (hz : z ∈ Q R) (hh : h ≤ 1)
    (ht : t ∈ Ioo 0 h) (hr : r ∈ Ioo 0 h) :
    z+1*t+I*r ∈ Metric.closedBall (0:ℂ) (2*R+2) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [one_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht.1,abs_of_pos hr.1]
  linarith only [entropy_Q_norm hz,ht.2,hr.2,hh]

theorem entropy_local_cont (hu : Continuous u) (h : ℝ) :
    Continuous (fun z => localDiff u z h / h^2) := by
  unfold localDiff gridDiff
  fun_prop

theorem grid_integral_limit (hu : ContDiff ℝ 2 u) (R : ℝ) :
    Tendsto (fun h => ∫ z in Q R,localDiff u z h/h^2) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in Q R,signedMix u z)) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (2*R+2)).bddAbove_image
    (mixed_cont hu 1 I).abs.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9*B)
    (Eventually.of_forall fun h => (entropy_local_cont hu.continuous h).aestronglyMeasurable)
    ?_ (entropy_integrable continuous_const R)
    (ae_restrict_of_ae (local_diff_limit_ae hu))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with h hh
  filter_upwards [ae_restrict_mem (entropy_Q_compact R).measurableSet] with z hz
  rw [Real.norm_eq_abs]
  refine (local_diff_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  obtain ⟨t,ht,s,hs,he⟩ := mean_corner hu z 1 I hh.1
  rw [← he]
  exact hB (mem_image_of_mem _ (entropy_corner_range hz hh.2 ht hs))

theorem GridBound.integral (h : GridBound R M C u) (hu : ContDiff ℝ 2 u) :
    (∫ z in Q R,signedMix u z) ≤ C*M := by
  apply le_of_tendsto (grid_integral_limit hu R)
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  rw [integral_div]
  exact (div_le_iff₀ (by positivity)).mpr ht

end Wolff
end Directions
