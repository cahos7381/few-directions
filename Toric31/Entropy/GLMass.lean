/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable (h : Twisted B q v A C L e)
variable {level : ℝ}

theorem gTagCharge (hl : (r:ℝ)*α≤level) {x : ℂ} (hx : x∈A) (q : Fin d → ℂ)
    (v : Fin r → ℂ) (U : Finset (Grid d)) (m : ℕ) (n : Grid d) :
    ((gTag q v A U m level n x).card:ℝ)*(r*α) ≤ ∑ z∈U, score q v A (n-corner m z) x := by
  rw [←nsmul_eq_mul,←sum_const]
  exact le_trans (sum_le_sum fun z hz => hl.trans (mem_filter.mp hz).2)
    (sum_le_sum_of_subset_of_nonneg (gTagSub ..) fun _ _ _ => score_nonneg q v _ hx)

theorem Twisted.mass (hr : 0<r) (ha : 0<α) (hl : (r:ℝ)*α<level)
    (U : Finset (Grid d)) (m : ℕ) :
    (∑ n∈U, ∑ x∈h.inputs U m level n, ((gTag q v A U m level n x).card:ℝ)) ≤
      U.card*(A.card:ℝ)*log A.card/(r*α) := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ n∈U, ∑ x∈A, ∑ z∈U, score q v A (n-corner m z) x := by
      refine sum_le_sum fun n _ => ?_
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show h.inputs U m level n ⊆ A from filter_subset ..)
        (fun x hx _ => sum_nonneg fun _ _ => score_nonneg q v _ hx))
      exact sum_le_sum fun _ hx => gTagCharge hl.le (mem_filter.mp hx).1 _ _ _ _ _
    _ = ∑ z∈U, ∑ n∈U, ∑ x∈A, score q v A (n-corner m z) x := by
      rw [sum_comm (s:=U) (t:=U)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := (sum_le_sum fun z _ => budget h.independent h.vectors A U
      (corner m z)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_assoc])

end Label.General

end ComplexGap


end Directions.Critical
