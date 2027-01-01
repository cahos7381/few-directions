/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Local.MLocLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed.Neigh

open Fibres Label Real
open scoped Pointwise Topology

variable {K : IntermediateField ℚ ℂ} {d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}

def kLine (K : IntermediateField ℚ ℂ) (t : ℂ) :=
  (Submodule.span K ({t} : Set ℂ)).toAddSubgroup

def kInfo (K : IntermediateField ℚ ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (n : Label.Grid d) (x : ℂ) :=
  ∑ j, Real.log (Fibres.size A (kLine K (Label.mono q n*v j)) x)

theorem kChain {ι : Type*} {u : ι → ℂ} (hu : LinearIndependent K u)
    (A : Finset ℂ) (s : Finset ι) :
    ∑ i ∈ s, entropy A (kLine K (u i)) ≤
      entropy A (Submodule.span K (u '' (s : Set ι))).toAddSubgroup := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact entropy_nonnegative _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm]
    refine (add_le_add_left ih _).trans (chain ?_ ?_ ?_ A)
    · intro x hx hx'
      have hd := hu.disjoint_span_image (s := ↑s) (t := {i})
        (Set.disjoint_singleton_right.mpr (show i ∉ (↑s : Set ι) from hi))
      rw [Set.image_singleton] at hd
      apply (Submodule.mem_bot K).mp
      rw [←disjoint_iff.mp hd]
      exact ⟨hx,hx'⟩
    · exact (Submodule.toAddSubgroup_le _ _).mpr (Submodule.span_mono
        (Set.image_mono (by simp)))
    · exact (Submodule.toAddSubgroup_le _ _).mpr (Submodule.span_mono
        (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem u (by simp))))

theorem kBudget (hq : AlgebraicIndependent K q)
    (hv : LinearIndependent (IntermediateField.adjoin K (Set.range q)) v)
    (A : Finset ℂ) (U : Finset (Label.Grid d)) (z : Label.Grid d) :
    ∑ n∈U, ∑ x∈A, kInfo K q v A (n-z) x ≤ (A.card:ℝ)*Real.log A.card := by
  let f := fun n : U => n.val-z
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have hh := (kChain (kAxes hq hv hi) A univ).trans (entropy_ceiling _ _)
  rw [Fintype.sum_prod_type] at hh
  simp_rw [entropy] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [←Finset.sum_attach]
  exact sum_congr rfl fun _ _ => sum_comm

end Mixed.Neigh

end ComplexGap


end Directions.Critical
