module

public import Directions.Margin.Tint28Inner

/-!
# Passing the average colour correlation to the product measure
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


theorem partial_cont (hu : ∀ w, ‖Z w‖ = 1) (hc : Continuous Z) :
    Continuous (fun p => ∫ q, corr Z (p,q) ∂μ) := by
  have ht := corr_cont hu hc
  refine continuous_of_dominated (bound := fun _ => (1:ℝ))
    (fun _ => (ht.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · exact fun _ => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact phase_norm hu _
  exact Eventually.of_forall fun _ => ht.comp (continuous_id.prodMk continuous_const)

theorem score_eq (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) :
    score A Z = empiricalReal A (fun p => empiricalReal A (fun q => corr Z (p,q))) := by
  simp only [score,empiricalReal,sum_product,←sum_div,sq]
  ring

theorem score_limit (hu : ∀ w, ‖Z w‖ = 1) (hc : Continuous Z)
    (hp : ∀ i, (Q i).Nonempty) (hb : ∀ i, ∀ z ∈ Q i, ‖z‖ ≤ B)
    (hl : EmpiricalLimit Q μ) :
    Tendsto (fun i => score (Q i) Z) atTop (𝓝 (∫ p, ∫ q, corr Z (p,q) ∂μ ∂μ)) := by
  have ha := real_empirical_limit hl _ (partial_cont (μ:=μ) hu hc)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hx : 0 < ε/2 := by positivity
  have ht : Continuous (Function.uncurry fun p q => corr Z (p,q)) := corr_cont hu hc
  filter_upwards [uniform hp hb hl (isCompact_closedBall (0:ℂ) B) ht hx,
    Metric.tendsto_nhds.mp ha _ hx] with i hw hv
  have hj := real_diff (hp i)
    (f:=fun p => empiricalReal (Q i) (fun q => corr Z (p,q)))
    (g:=fun p => ∫ q, corr Z (p,q) ∂μ)
    (fun p hp' => (hw p (by simpa using hb i p hp')).le)
  rw [←Real.dist_eq,←score_eq] at hj
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hj hv).trans_eq (add_halves ε))

end BandGap.Tint

end Directions
