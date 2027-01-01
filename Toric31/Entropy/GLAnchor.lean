/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLClean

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

include h in
theorem Twisted.anchor (hr : 0<r) (hm : 0<m) (hρ : 0<ρ) (hb : β<ρ)
    (hu : level≤(r:ℝ)*β) {n : Grid d} (hn : n∈U) {D : Finset ℂ} (hD : D⊆A) :
    (D.card:ℝ) - (D.filter fun x => n∈gTag q v A U m level n x).card ≤
      (C*exp ρ+ρ*d*m*L)*e/(ρ-β) := by
  rw [missing,le_div_iff₀ (sub_pos.mpr hb)]
  apply le_of_mul_le_mul_left _ (show 0<(r:ℝ) by positivity)
  rw [←mul_assoc (r:ℝ) (_+_),←mul_assoc,mul_comm (r:ℝ) ((_ : Finset ℂ).card:ℝ),
    mul_assoc]
  refine le_trans ?_ (h.local_deficit hm n hρ.le)
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show (D.filter fun x => ¬ n∈gTag q v A U m level n x) ⊆ A from (filter_subset ..).trans hD) (fun _ _ _ => le_max_right _ _))
  refine sum_le_sum fun x hx => le_trans ?_ (le_max_left _ _)
  have hx' := (mem_filter.mp hx).2
  have hl : score q v A (n-corner m n) x < level :=
    lt_of_not_ge fun hv => hx' (mem_filter.mpr ⟨hn,hv⟩)
  linarith only [hl,hu]

theorem Twisted.total_anchor (hr : 0<r) (hm : 0<m) (hρ : 0<ρ) (hb : β<ρ)
    (hu : level≤(r:ℝ)*β) (U : Finset (Grid d)) :
    (∑ n∈U, ((h.inputs U m level n).card:ℝ)) -
      (∑ n∈U, (((h.inputs U m level n).filter
        fun x => n∈gTag q v A U m level n x).card:ℝ)) ≤
      U.card*(C*exp ρ+ρ*d*m*L)*e/(ρ-β) := by
  rw [←sum_sub_distrib]
  refine (sum_le_sum fun n hn => h.anchor hr hm hρ hb hu hn
    (show h.inputs U m level n⊆A from filter_subset ..)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Label.General

end ComplexGap


end Directions.Critical
