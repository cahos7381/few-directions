module

public import Directions.Rigidity.Trace27EntropyAngle

/-!
# The integral of the mixed remainder is controlled by the Euler bound
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

open Real

variable {ε p q : ℝ}

theorem cross_cont (hf : Continuous f) (hg : Continuous g) (hε : 0 < ε) :
    Continuous (fun z => cross ε (f z) (g z)) := by
  have hs : Continuous (fun z => side ε (g z)) := by unfold side; fun_prop
  have hn : ∀ z, side ε (g z) ≠ 0 := fun _ => (side_pos hε _).ne'
  exact (hg.div hs hn).mul (Real.continuous_arctan.comp (hf.div hs hn))

theorem mixed_term_cont (hu : ContDiff ℝ 2 u) (hε : 0 < ε) :
    Continuous (mixedTerm ε u) := by
  have ha : Continuous (dx u) := (partial_c1 hu 1).continuous
  have hb : Continuous (dy u) := (partial_c1 hu I).continuous
  exact ((cross_cont ha hb hε).add (cross_cont hb ha hε)).mul (mixed_cont hu 1 I)

theorem entropy_lap_cont (hu : ContDiff ℝ 2 u) :
    Continuous (lap u) :=
  (mixed_cont hu 1 1).add (mixed_cont hu I I)

theorem entropy_density_cont (hu : ContDiff ℝ 2 u) (hε : 0 < ε) :
    Continuous (density ε u) := by
  have ha : Continuous (dx u) := (partial_c1 hu 1).continuous
  have hb : Continuous (dy u) := (partial_c1 hu I).continuous
  exact (((((ha.pow 2).add (hb.pow 2)).add (continuous_const (y := ε^2))).log
    (fun z => by change dx u z ^ 2 + dy u z ^ 2 + ε^2 ≠ 0; positivity)).div_const 2).mul (entropy_lap_cont hu)

theorem mixed_term_bound (hε : 0 < ε) (u : ℂ → ℝ) (z : ℂ) :
    ‖mixedTerm ε u z‖ ≤ π * |dy (dx u) z| := by
  rw [Real.norm_eq_abs,mixedTerm,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (cross_bound hε _ _)
    (cross_bound hε _ _)).trans_eq (add_halves _))

theorem mixed_term_limit (hu : ContDiff ℝ 2 u) (R : ℝ) :
    Tendsto (fun ε => ∫ z in Q R,mixedTerm ε u z) (𝓝[>] (0:ℝ))
      (𝓝 (π/2 * ∫ z in Q R,signedMix u z)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => π * |dy (dx u) z|)
    ?_ ?_ (entropy_integrable (continuous_const.mul (mixed_cont hu 1 I).abs) R) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (mixed_term_cont hu hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ (mixed_term_bound hε u)
  apply ae_of_all
  intro z
  rw [signedMix,← mul_assoc]
  exact (angle_limit _ _).mul_const _

theorem GridBound.mixed (h : GridBound R M C u) (hu : ContDiff ℝ 2 u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),(∫ z in Q R,mixedTerm ε u z) < π/2 * (C*M) + 1 :=
  (mixed_term_limit hu R).eventually_lt_const
    ((mul_le_mul_of_nonneg_left (h.integral hu) (by positivity)).trans_lt
      (lt_add_one _))

end Wolff
end Directions
