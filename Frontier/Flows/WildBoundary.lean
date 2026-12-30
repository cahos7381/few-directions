/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildFrame
public import Lift30.Flows.DrawingBoundary

/-!
# Boundary cost for the physical sweep
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wild.Paths
namespace Drawing

open Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
variable {B : ℝ}

instance borel_record : BorelSpace Wild.Paths.Record :=
  Pi.borelSpace (X := fun _ : Tail.Window => ℤ → ℤ → Bool)

instance metric_state : MetricSpace (State B) :=
  TopologicalSpace.metrizableSpaceMetric (State B)

instance measurable_singleton : MeasurableSingletonClass (State B) :=
  ⟨fun _ => isClosed_singleton.measurableSet⟩

open Rank.Drawing (sums_bound)

theorem rect_bound_first (P : Finset ℂ) (f : Tail.Window → ℝ) {C : ℝ}
    (h : ∀ w, |f w| ≤ C) :
    |∑ w ∈ box P, (f (w+(1,0)) - f w)| ≤ (P.card:ℝ)*(2*C) := by
  rw [box, sum_product_right, ← sites_card P]
  exact sums_bound _ _ (count P) (fun i j => f (j,i))
    (fun _ _ => h _) (fun _ => by simp [labels])

theorem rect_bound_second (P : Finset ℂ) (f : Tail.Window → ℝ) {C : ℝ}
    (h : ∀ w, |f w| ≤ C) :
    |∑ w ∈ box P, (f (w+(0,1)) - f w)| ≤ (count P:ℝ)*(2*C) := by
  rw [box, sum_product, ← labels_card P]
  exact sums_bound _ _ P.card (fun i j => f (i,j))
    (fun _ _ => h _) (fun _ => by simp [sites])

def lawOn (S : Sheet B) (hp : (box S.points).Nonempty) : ProbabilityMeasure (State B) :=
  sample (box S.points) hp S.state

theorem integral_shift (S : Sheet B) (hp : (box S.points).Nonempty)
    (a : Tail.Window) (g : C(State B, ℝ)) :
    |(∫ x, g (shift a x) ∂(lawOn S hp : Measure _)) -
      ∫ x, g x ∂(lawOn S hp : Measure _)| =
      ((count S.points:ℝ) * S.points.card)⁻¹ *
        |∑ w ∈ box S.points, (g (S.state (w+a))-g (S.state w))| := by
  unfold lawOn
  rw [integral_sample, integral_sample, ← mul_sub, ← sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity), box_card, Nat.cast_mul]
  simp_rw [S.state_shift]

theorem first_bound (S : Sheet B) (hp : (box S.points).Nonempty)
    (g : C(State B, ℝ)) :
    |(∫ x, g (shift (1,0) x) ∂(lawOn S hp : Measure _)) -
      ∫ x, g x ∂(lawOn S hp : Measure _)| ≤ (2 * ‖g‖) / count S.points := by
  have ht := hp.card_pos
  rw [box_card] at ht
  have h₁ := Nat.pos_of_mul_pos_left ht
  rw [integral_shift]
  refine (mul_le_mul_of_nonneg_left (rect_bound_first S.points (fun w => g (S.state w))
    (fun w => test_bound g (S.state w))) (by positivity : 0 ≤
      ((count S.points:ℝ)*S.points.card)⁻¹)).trans ?_
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity), div_eq_inv_mul]

theorem second_bound (S : Sheet B) (hp : (box S.points).Nonempty)
    (g : C(State B, ℝ)) :
    |(∫ x, g (shift (0,1) x) ∂(lawOn S hp : Measure _)) -
      ∫ x, g x ∂(lawOn S hp : Measure _)| ≤ (2 * ‖g‖) / S.points.card := by
  have ht := hp.card_pos
  rw [box_card] at ht
  have h₁ : 0 < count S.points := Nat.pos_of_mul_pos_right ht
  rw [integral_shift]
  refine (mul_le_mul_of_nonneg_left (rect_bound_second S.points (fun w => g (S.state w))
    (fun w => test_bound g (S.state w))) (by positivity : 0 ≤
      ((count S.points:ℝ)*S.points.card)⁻¹)).trans ?_
  rw [mul_inv, mul_comm _ (_:ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ (by positivity), div_eq_inv_mul]

end Drawing

end Directions.BandGap.Lift.Rank.Wild
