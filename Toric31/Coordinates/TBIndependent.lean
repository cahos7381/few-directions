/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Basis

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}

theorem exchange (hi : AlgebraicIndependent ℚ g)
    (ha : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range q)) (g i)) :
    AlgebraicIndependent ℚ q := by
  let M := AlgebraicIndependent.matroid ℚ ℂ
  have hg : M.Indep (Set.range g) := hi.to_subtype_range
  have hs : Set.range g ⊆ M.closure (Set.range q) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact ha i
  obtain ⟨U,hU,hus⟩ := hg.subset_isBasis_of_subset hs
  obtain ⟨V,hV⟩ := M.exists_isBasis (Set.range q)
  have hb := hV.indep.isBasis_closure
  rw [hV.closure_eq_closure] at hb
  have hle : (Set.univ : Set (Fin d)).encard ≤ V.encard := by
    rw [hb.encard_eq_encard hU,Set.encard_univ,←hi.injective.encard_range]
    exact Set.encard_le_encard hus
  have hle' : (Set.range q).encard ≤ (Set.univ : Set (Fin d)).encard := by
    simpa using Set.encard_image_le q Set.univ
  have hvq := ((Set.finite_range q).subset hV.subset).eq_of_subset_of_encard_le
    hV.subset (hle'.trans hle)
  have hqi : Function.Injective q := by
    apply Set.injOn_univ.mp
    apply Set.finite_univ.injOn_of_encard_image_eq
    rw [Set.image_univ]
    exact le_antisymm hle' (hvq ▸ hle)
  apply (algebraicIndependent_subtype_range hqi).mp
  rw [←hvq]
  exact hV.indep

theorem independent (hi : AlgebraicIndependent ℚ g) (hm : 0<m)
    (hp : ∀ i, ∃ b : Grid d, g i ^ m = mono q b) : AlgebraicIndependent ℚ q := by
  apply exchange hi
  intro i
  obtain ⟨b,hb⟩ := hp i
  apply IsAlgebraic.of_pow hm
  rw [hb,mono]
  suffices ∀ s : Finset (Fin d), IsAlgebraic (Algebra.adjoin ℚ (Set.range q))
      (∏ j∈s,q j ^ b j) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact isAlgebraic_one
  | @insert j s hj ih =>
    rw [prod_insert hj]
    refine IsAlgebraic.mul ?_ ih
    have hqj : IsAlgebraic (Algebra.adjoin ℚ (Set.range q)) (q j) :=
      isAlgebraic_algebraMap (⟨_,Algebra.subset_adjoin (Set.mem_range_self j)⟩ :
        Algebra.adjoin ℚ (Set.range q))
    cases b j with
    | ofNat k => simpa using hqj.pow k
    | negSucc k => rw [zpow_negSucc]; exact (hqj.pow _).inv

end Toric.Basis

end ComplexGap


end Directions.Critical
