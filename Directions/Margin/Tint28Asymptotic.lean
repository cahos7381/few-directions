module

public import Directions.Margin.Tint28Extend

/-!
# A weak direction inequality on marked samples of positive relative size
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
variable {R : ℕ → Finset ℂ} {e : ℕ → ℝ} {D : ℝ}


structure Admission (R Q : ℕ → Finset ℂ) (μ : Measure ℂ)
    (e : ℕ → ℝ) (B c D : ℝ) : Prop where
  grouped : ∀ i, Grouped (R i) (Q i) (e i)
  sub : ∀ i, Q i ⊆ R i
  positive : ∀ i, (Q i).Nonempty
  many : ∀ i, ((R i).card:ℝ) ≤ D * (Q i).card
  slack : ∀ i, 0 ≤ e i
  small : Tendsto e atTop (𝓝 0)
  threshold : 3/2 ≤ c
  bounded : ∀ i, ∀ p ∈ R i, ‖p‖ ≤ B
  ratio : ∀ i, ((lines (R i)).card:ℝ) ≤ c * (R i).card
  weak : EmpiricalLimit Q μ

theorem approx_bound (h : Admission R Q μ e B c D)
    (hu : ∀ w, ‖Z w‖ = 1) (hc : Continuous Z) (he : 0 < ε) :
    -total μ Z ≤ (2*c-3)*D + ε/2*D^2 := by
  have hl : Tendsto (fun i => -score (Q i) Z) atTop (𝓝 (-total μ Z)) :=
    (score_limit hu hc h.positive (fun i p hp => h.bounded i p (h.sub i hp)) h.weak).neg
  have hr : Tendsto (fun i => (2*c-3+e i)*D + (ε/2+2*e i)*D^2) atTop
      (𝓝 ((2*c-3)*D + ε/2*D^2)) := by
    simpa using (((h.small.const_add (2*c-3)).mul_const D).add
      (((h.small.const_mul 2).const_add (ε/2)).mul_const (D^2)))
  obtain ⟨ρ,hρ,ht⟩ := approx_eventually hc B he
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [h.small.eventually_lt_const hρ] with i hi
  exact score_estimate (h.grouped i) (h.sub i) (h.positive i) (h.many i)
    (h.slack i) h.threshold hu (h.bounded i) (ht hi) he.le (h.ratio i)

theorem marked_test (h : Admission R Q μ e B c D)
    (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    -total μ Z ≤ (2*c-3)*D := by
  refine extend_to_unit ?_ hu hz
  intro W hu hc
  obtain ⟨ε,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hl := ((ht.div_const 2).mul_const (D^2)).const_add ((2*c-3)*D)
  rw [zero_div,zero_mul,add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun i => approx_bound h hu hc (hp i))

end BandGap.Tint

end Directions
