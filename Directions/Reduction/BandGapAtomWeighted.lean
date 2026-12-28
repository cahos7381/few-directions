module

public import Directions.Reduction.BandGapAtomCapacity

/-!
# The weighted lower bound excludes concentration on finitely many sites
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

variable {P V S : Finset ℂ} {x y z u d : ℂ} {r δ : ℝ}

/-- Distinct site directions spend disjoint parts of the sample direction budget. -/
theorem parcel_weighted (hg : General P) (hn : ¬ Collinear ℝ (↑V : Set ℂ))
    (hr : 0 < r) (hd : 0 < δ) (hs : Spaced V r) (hs' : Spaced (codes V) δ)
    (hf : Faithful V r δ) (hm : ∀ z ∈ V, (parcel P r z).Nonempty) :
    2 * (∑ x ∈ V, (parcel P r x).card) ≤ (lines P).card + (lines V).card :=
  (jamison_weight_two hn (parcel_capacity hg hr hs hm)).trans
    (Occupancy.total_range (P := P) (Occupancy.span_disjoint P (parcel_apart P hs' hd hf))
      (fun _ _ => filter_subset _ _))

theorem weighted_mass {μ : Measure ℂ} [IsProbabilityMeasure μ] (hg : General P)
    (hn : ¬ Collinear ℝ (↑V : Set ℂ))
    (hr : 0 < r) (hd : 0 < δ) (hs : Spaced V r) (hs' : Spaced (codes V) δ)
    (hf : Faithful V r δ) (hm : ∀ z ∈ V, (parcel P r z).Nonempty ∧
      9/10 * μ.real {z} * P.card < (parcel P r z).card) :
    2 * (9/10 * μ.real V * P.card) ≤ ((lines P).card : ℝ) + (lines V).card := by
  have hlow : 9/10 * μ.real V * P.card ≤ (↑(∑ x ∈ V, (parcel P r x).card) : ℝ) := by
    rw [parcel_mass, mul_sum, sum_mul, Nat.cast_sum]
    exact sum_le_sum (fun p h => (hm p h).2.le)
  refine (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact_mod_cast parcel_weighted hg hn hr hd hs hs' hf (fun _ h => (hm _ h).1)

end BandGap

end Directions
