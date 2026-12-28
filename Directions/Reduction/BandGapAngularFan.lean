module

public import Directions.Reduction.BandGapAngularCut

/-!
# Comparing one finite observer with the full sample direction count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem fan_sum (hg : General P) (hp : p ∈ P) (hf : UnitTest f) (n : ℕ) :
    Frost.average P.card P (sightTest f n p) ≤ Frost.average P.card (codes P) f := by
  have hi := hg.fan_injective hp (erase_subset p P) (notMem_erase _ _)
  have hs : (P.erase p).image (fan p) ⊆ codes P := by
    refine image_subset_iff.mpr ?_
    intro q hq
    exact code_sub_mem (mem_erase.mp hq).2 hp (mem_erase.mp hq).1
  unfold Frost.average
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_erase_add _ _ hp, sight_zero, add_zero]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hs (fun d _ _ => (hf.2 d).1))
  rw [sum_image hi]
  exact sum_le_sum (fun q _ => (sight_bounds hf n p q).2.2)

theorem sight_cont_right (hf : UnitTest f) (n : ℕ) (p : ℂ) :
    Continuous (sightTest f n p) :=
  (sight_cont hf n).comp (continuous_const.prodMk continuous_id)

theorem sight_cont_left (hf : UnitTest f) (n : ℕ) (q : ℂ) :
    Continuous (fun p => sightTest f n p q) :=
  (sight_cont hf n).comp (continuous_id.prodMk continuous_const)

theorem sight_norm (hf : UnitTest f) (n : ℕ) (p q : ℂ) :
    ‖sightTest f n p q‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sight_bounds hf n p q).1]
  exact (sight_bounds hf n p q).2.2.trans (hf.2 _).2

end BandGap

end Directions
