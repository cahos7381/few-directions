/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)
variable {U : Finset (Grid d)} {α β ρ level : ℝ}

theorem tag_charge (hl : (r:ℝ)*α≤level) (hx : x∈A) (q : Fin d → ℂ)
    (v : Fin r → ℂ) (U : Finset (Grid d)) (m : ℕ) (n : Grid d) :
    ((tag q v A U m level n x).card:ℝ)*(r*α) ≤ ∑ z∈U, info q v A (n-corner m z) x := by
  rw [←nsmul_eq_mul,←sum_const]
  exact le_trans (sum_le_sum fun z hz => hl.trans (mem_filter.mp hz).2)
    (sum_le_sum_of_subset_of_nonneg (tag_sub ..) fun _ _ _ => info_nonneg q v _ hx)

theorem Frame.mass (hr : 0<r) (ha : 0<α) (hl : (r:ℝ)*α<level)
    (U : Finset (Grid d)) (m : ℕ) :
    (∑ n∈U, ∑ x∈h.inputs U m level n, ((tag q v A U m level n x).card:ℝ)) ≤
      U.card*(A.card:ℝ)*log A.card/(r*α) := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ n∈U, ∑ x∈A, ∑ z∈U, info q v A (n-corner m z) x := by
      refine sum_le_sum fun n _ => ?_
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show h.inputs U m level n ⊆ A from filter_subset ..)
        (fun x hx _ => sum_nonneg fun _ _ => info_nonneg q v _ hx))
      exact sum_le_sum fun _ hx => tag_charge hl.le (mem_filter.mp hx).1 _ _ _ _ _
    _ = ∑ z∈U, ∑ n∈U, ∑ x∈A, info q v A (n-corner m z) x := by
      rw [sum_comm (s:=U) (t:=U)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := (sum_le_sum fun z _ => budget h.independent h.vectors A U
      (corner m z)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_assoc])


end Label

end ComplexGap

end Directions.Critical
