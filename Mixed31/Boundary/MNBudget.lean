/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNScore

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Sum the vertical variations separately for each independent
Laurent direction, then apply the entropy budget over K. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}
open Label (Grid mono unit corner)
variable {d r C L e H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {U : Finset (Grid (d+1))}

variable (h : Cover K u ρ D c m T) (hu : u≠0) (hk : u∈K)
  (hi : AlgebraicIndependent K q)

include hu hk hi

theorem slice_gain (hx : x∈A) (ha : a≠0) (U : Finset (Grid (d+1))) (w : Grid d)
    (z : Grid (d+1)) :
    ∑ n∈slice U w, gain A h.S u m (mono (factors u q) (n-z)*a) x ≤
      (m:ℝ)*log (Fibres.size A (kLine K (mono q (w-dropBase z)*a)) x) := by
  have ht : mono q (w-dropBase z)*a≠0 := mul_ne_zero
    (prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hi.transcendental i).ne_zero) ha
  have hv := gain_capacity h hu hk ht hx ((slice U w).image fun n => n 0-z 0)
  rw [sum_image (index_inj U w z)] at hv
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) hv
  rw [mono_fiber u q (mem_filter.mp hn).2]

theorem slice_score (hv : LinearIndependent (IntermediateField.adjoin K (Set.range q)) v)
    (hx : x∈A) (U : Finset (Grid (d+1))) (w : Grid d) (z : Grid (d+1)) :
    ∑ n∈slice U w, score h.S u m q v A (n-z) x ≤
      (m:ℝ)*kInfo K q v A (w-dropBase z) x := by
  unfold score kInfo
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => slice_gain h hu hk hi hx (hv.ne_zero j) U w z

theorem budget (hv : LinearIndependent (IntermediateField.adjoin K (Set.range q)) v)
    (A : Finset ℂ) (U : Finset (Grid (d+1))) (z : Grid (d+1)) :
    ∑ n∈U, ∑ x∈A, score h.S u m q v A (n-z) x ≤ (m:ℝ)*(A.card:ℝ)*log A.card := by
  have hb := kBudget hi hv A (U.image dropBase) (dropBase z)
  have hm : ∀ n∈U, dropBase n∈U.image dropBase := fun _ hn => mem_image_of_mem _ hn
  rw [mul_assoc,←sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ hx => slice_score h hu hk hi hv hx U w z

end Directions.Critical.ComplexGap.Mixed.Neigh
