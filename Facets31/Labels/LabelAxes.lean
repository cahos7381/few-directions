/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelLaurent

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

abbrev field (q : Fin d → ℂ) := IntermediateField.adjoin ℚ (Set.range q)

theorem mono_mem (q : Fin d → ℂ) (a : Grid d) : mono q a ∈ field q :=
  prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)) _

theorem axes {ι : Type*} [Fintype ι] (hq : AlgebraicIndependent ℚ q)
    (hv : LinearIndependent (field q) v) {u : ι → Grid d} (hu : Function.Injective u) :
    LinearIndependent ℚ (fun p : ι × Fin r => mono q (u p.1)*v p.2) := by
  let z : ι → field q := fun i => ⟨mono q (u i),mono_mem _ _⟩
  rw [Fintype.linearIndependent_iff]
  intro g h p
  rw [Fintype.sum_prod_type,sum_comm] at h
  have hh : ∑ j, (∑ i, g (i,j) • z i) • v j = 0 := by
    simpa only [sum_smul,smul_assoc,show ∀ i j, z i • v j = mono q (u i)*v j from
      fun i j => rfl] using h
  have hh' := Fintype.linearIndependent_iff.mp hv _ hh p.2
  have hy : ∑ i, g (i,p.2) • mono q (u i) = 0 := by
    simpa [z] using congrArg (fun t : field q => (t:ℂ)) hh'
  exact Fintype.linearIndependent_iff.mp (independent hq hu) (fun i => g (i,p.2)) hy p.1

def info (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (n : Grid d) (x : ℂ) :=
  ∑ j, log (size A (line (mono q n*v j)) x)

theorem info_nonneg (q : Fin d → ℂ) (v : Fin r → ℂ) (n : Grid d) (hx : x∈A) :
    0 ≤ info q v A n x := sum_nonneg fun _ _ => log_nonneg (size_one _ hx)

theorem budget (hq : AlgebraicIndependent ℚ q) (hv : LinearIndependent (field q) v)
    (A : Finset ℂ) (U : Finset (Grid d)) (b : Grid d) :
    ∑ n∈U, ∑ x∈A, info q v A (n-b) x ≤ (A.card:ℝ)*log A.card := by
  let f := fun n : U => n.val-b
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have hh := flag (axes hq hv hi) A univ
  rw [Fintype.sum_prod_type] at hh
  simp_rw [entropy] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [←Finset.sum_attach]
  exact sum_congr rfl fun _ _ => sum_comm


end Label

end ComplexGap

end Directions.Critical
