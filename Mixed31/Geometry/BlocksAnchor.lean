/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksSweep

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

theorem Certificate.choose (hm : 0<m) (M : ℕ) (hab : α<β) :
    let U := box d (m*M)
    ∃ level, (m:ℝ)*α<level ∧ level≤(m:ℝ)*β ∧
      U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U level n).card:ℝ) ≤
        U.card*(B.card:ℝ)*M^d*(C*e)/(m*β-m*α) := by
  intro U
  have hh := mul_lt_mul_of_pos_left hab (show 0<(m:ℝ) by positivity)
  obtain ⟨level,hl,hu,he⟩ := threshold
    (show ∀ w∈checks B U A M, h.low w ≤ h.high w from
      fun _ _ => (min_le_left _ _).trans (le_max_left _ _)) hh
  exact ⟨_,hl,hu,((h.bad hm M level).trans he).trans
    (div_le_div_of_nonneg_right (h.cross_cost U M) (sub_nonneg.mpr hh.le))⟩

theorem Certificate.anchor (hm : 0<m) (hb : β<ρ)
    (hu : level≤(m:ℝ)*β) {n : Grid d} (hn : n∈U) {D : Finset ℂ} (hD : D⊆A) :
    (D.card:ℝ) - (D.filter fun x => n∈tagOf h.input U m level n x).card ≤
      C*((A.card:ℝ)+(m:ℝ)^2*e)/(m*ρ-m*β) := by
  have he := mul_lt_mul_of_pos_left hb (show 0<(m:ℝ) by positivity)
  rw [missing,le_div_iff₀ (sub_pos.mpr he)]
  refine le_trans ?_ (h.deficit n)
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show
    (D.filter fun x => ¬ n∈tagOf h.input U m level n x) ⊆ A from (filter_subset ..).trans hD)
    (fun _ _ _ => le_max_right _ _))
  refine sum_le_sum fun x hx => le_trans ?_ (le_max_left _ _)
  have hl : h.input (n-corner m n) x < level :=
    lt_of_not_ge fun hv => (mem_filter.mp hx).2 (mem_filter.mpr ⟨hn,hv⟩)
  linarith only [hl,hu]

theorem Certificate.anchors (hm : 0<m) (hb : β<ρ) (hu : level≤(m:ℝ)*β)
    (U : Finset (Grid d)) :
    (∑ n∈U, ((h.inputs U level n).card:ℝ)) -
      (∑ n∈U, (((h.inputs U level n).filter fun x => n∈tagOf h.input U m level n x).card:ℝ)) ≤
      U.card*(C*((A.card:ℝ)+(m:ℝ)^2*e))/(m*ρ-m*β) := by
  rw [←sum_sub_distrib]
  refine (sum_le_sum fun n hn => h.anchor hm hb hu hn
    (show h.inputs U level n⊆A from filter_subset ..)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring


end Blocks

end Label

end ComplexGap

end Directions.Critical
