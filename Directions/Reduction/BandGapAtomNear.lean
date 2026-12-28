module

public import Directions.Reduction.BandGapAtomLine

/-!
# Every support point supplies a finite cluster, with quantitative mass for atoms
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

variable {p : ℂ} {r : ℝ}

def parcel (P : Finset ℂ) (r : ℝ) (p : ℂ) :=
  P.filter fun z => dist p z < r

theorem cone_lower (μ : Measure ℂ) [IsProbabilityMeasure μ] (p : ℂ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    r * μ.real {p} ≤ ∫ z, cone p r z ∂μ := by
  have hm := measurableSet_singleton p
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have hc : Integrable (cone p r) μ := by
    refine Integrable.of_bound (cone_cont p r).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact cone_le p z hr'
  rw [← integral_indicator_one hm, ← integral_const_mul]
  refine integral_mono (hi.const_mul r) hc (fun z => ?_)
  by_cases he : z = p
  · simp [he, cone, max_eq_right hr.le]
  simpa [he] using cone_nonneg p r z

theorem cone_upper (P : Finset ℂ) (p : ℂ) (hr : 0 < r) :
    (∑ z ∈ P, cone p r z) ≤ (parcel P r p).card * r := by
  rw [← nsmul_eq_mul, ← sum_const, parcel, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · exact max_le hr.le (sub_le_self _ (norm_nonneg _))
  · next h =>
      rw [dist_eq_norm] at h
      exact max_le le_rfl (sub_nonpos.mpr (le_of_not_gt h))

theorem parcel_density (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hx : p ∈ live μ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ i in atTop, 9/10 * μ.real {p} * (P i).card < (parcel (P i) r p).card := by
  have hi := cone_integral (hx r hr) hr'
  have hc : 9/10 * μ.real {p} * r < ∫ z, cone p r z ∂μ := by
    linarith [cone_lower μ p hr hr']
  filter_upwards [(real_empirical_limit hl _ (cone_cont p r)).eventually_const_lt hc] with i h
  have hn : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  rw [lt_div_iff₀ hn] at h
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith [cone_upper (P i) p hr]

theorem parcel_eventually (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    {V : Finset ℂ} (hv : ∀ p ∈ V, p ∈ live μ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ i in atTop, ∀ p ∈ V,
      (parcel (P i) r p).Nonempty ∧
      9/10 * μ.real {p} * (P i).card < (parcel (P i) r p).card := by
  refine (eventually_all_finset V).mpr fun p h => ?_
  filter_upwards [parcel_density hl hp (hv p h) hr hr'] with i hi
  have hn : (0:ℝ) < (parcel (P i) r p).card :=
    lt_of_le_of_lt (by positivity) hi
  exact ⟨card_pos.mp (by exact_mod_cast hn), hi⟩

end BandGap

end Directions
