/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

variable (h : Certificate B A e m C ρ)
variable {level : ℝ}

theorem Certificate.charge (hl : (m:ℝ)*α≤level) {x : ℂ} (hx : x∈A) (U : Finset (Grid d)) (n : Grid d) :
    ((tagOf h.input U m level n x).card:ℝ)*(m*α) ≤ ∑ z∈U, h.input (n-corner m z) x := by
  rw [←nsmul_eq_mul,←sum_const]
  exact le_trans (sum_le_sum fun z hz => hl.trans (mem_filter.mp hz).2)
    (sum_le_sum_of_subset_of_nonneg (tag_subset ..) fun _ _ _ => h.nonneg _ _ hx)

theorem Certificate.mass (hm : 0<m) (ha : 0<α) (hl : (m:ℝ)*α<level)
    (U : Finset (Grid d)) :
    (∑ n∈U, ∑ x∈h.inputs U level n, ((tagOf h.input U m level n x).card:ℝ)) ≤
      U.card*((m:ℝ)*A.card*log A.card)/(m*α) := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ n∈U, ∑ x∈A, ∑ z∈U, h.input (n-corner m z) x := by
      refine sum_le_sum fun n _ => ?_
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show h.inputs U level n ⊆ A from filter_subset ..)
        (fun x hx _ => sum_nonneg fun _ _ => h.nonneg _ _ hx))
      exact sum_le_sum fun _ hx => h.charge hl.le (mem_filter.mp hx).1 _ _
    _ = ∑ z∈U, ∑ n∈U, ∑ x∈A, h.input (n-corner m z) x := by
      rw [sum_comm (s:=U) (t:=U)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := (sum_le_sum fun z _ => h.capacity U
      (corner m z)).trans_eq (by rw [sum_const,nsmul_eq_mul])



end Blocks

end Label

end ComplexGap

end Directions.Critical
