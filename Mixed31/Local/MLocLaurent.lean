/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankLines
public import Facets31.Labels.LabelAxes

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
theorem kIndependent {ι : Type*} [Fintype ι] (hq : AlgebraicIndependent K q)
    {u : ι → Grid d} (hu : Function.Injective u) :
    LinearIndependent K (fun i => mono q (u i)) := by
  obtain ⟨N,hN⟩ := Finite.bddAbove_range
    (fun p : ι × Fin d => (u p.1 p.2).natAbs)
  have hh (i : ι) (j : Fin d) : (u i j).natAbs ≤ N := hN (Set.mem_range_self (i,j))
  let f : ι → Fin d → Fin (2*N+1) := fun i j =>
    ⟨(u i j + (N:ℤ)).toNat,by have := hh i j;omega⟩
  have hf : Function.Injective f := by
    intro i k he
    apply hu
    funext j
    have hj := congrArg Fin.val (congrFun he j)
    dsimp [f] at hj
    have := hh i j
    have := hh k j
    omega
  let a : Grid d := fun _ => N
  apply LinearIndependent.of_comp (LinearMap.mulRight K (mono q a))
  convert (MixedRank.word_independent hq (2*N)).comp f hf using 1
  funext i
  change mono q (u i) * mono q a = ∏ j, q j ^ (f i j : ℕ)
  have he : mono q (u i+a) = mono q (u i)*mono q a := by
    simp only [mono,Pi.add_apply,zpow_add₀ (hq.transcendental _).ne_zero,prod_mul_distrib]
  rw [←he]
  refine prod_congr rfl fun j _ => ?_
  rw [←zpow_natCast]
  congr 1
  simp only [Pi.add_apply,a,f]
  exact (Int.toNat_of_nonneg (by have := hh i j;omega)).symm


abbrev kField (K : IntermediateField ℚ ℂ) (q : Fin d → ℂ) := IntermediateField.adjoin K (Set.range q)

theorem kMonoMem (q : Fin d → ℂ) (a : Grid d) : mono q a ∈ kField K q :=
  prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K _
    (Set.mem_range_self i)) _

theorem kAxes {ι : Type*} [Fintype ι] (hq : AlgebraicIndependent K q)
    (hv : LinearIndependent (kField K q) v) {u : ι → Grid d} (hu : Function.Injective u) :
    LinearIndependent K (fun p : ι × Fin r => mono q (u p.1)*v p.2) := by
  let z : ι → kField K q := fun i => ⟨mono q (u i),kMonoMem _ _⟩
  rw [Fintype.linearIndependent_iff]
  intro g h p
  rw [Fintype.sum_prod_type,sum_comm] at h
  have hh : ∑ j, (∑ i, g (i,j) • z i) • v j = 0 := by
    simpa only [sum_smul,smul_assoc,show ∀ i j, z i • v j = mono q (u i)*v j from
      fun i j => rfl] using h
  have hh' := Fintype.linearIndependent_iff.mp hv _ hh p.2
  have hy : ∑ i, g (i,p.2) • mono q (u i) = 0 := by
    simpa [z] using congrArg (fun t : kField K q => (t:ℂ)) hh'
  exact Fintype.linearIndependent_iff.mp (kIndependent hq hu) (fun i => g (i,p.2)) hy p.1


end Mixed.Neigh

end ComplexGap


end Directions.Critical
