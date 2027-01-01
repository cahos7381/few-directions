/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightFibers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

namespace Config

variable {d n r : ℕ} {q : Fin d → ℂ} (P : Config q n r)

/-! Every non-anchor contributes one basis vector, scaled by a
nonzero element of the multiplier field. -/

def factor (i : Fin n) : ℂ :=
  (1-q P.base)*(1/ordinate q (P.level i))*(weight i:ℂ)

theorem factor_mem (i : Fin n) : P.factor i∈field q :=
  mul_mem (mul_mem (sub_mem (one_mem _) (IntermediateField.subset_adjoin _ _
    (Set.mem_range_self _))) (div_mem (one_mem _) (ordinate_mem _ _)))
    (SubfieldClass.ratCast_mem _ _)

theorem factor_ne (i : Fin n) : P.factor i≠0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (P.positive.one_ne _).symm)
    (div_ne_zero one_ne_zero (P.positive.nz _))) (by exact_mod_cast (weight_pos i).ne')

theorem formula (i : Fin n) :
    twist first P.second (P.site i) = P.factor i*P.v (P.pick i) := by
  simp only [twist,bracket,chart,first,second,site,one_div,inv_inv,factor]
  ring

theorem sample_span :
    Submodule.span (field q) (samples P.template first P.second:Set ℂ) =
      Submodule.span (field q) (Set.range P.v) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases P.mem_template.mp hz with rfl|rfl|⟨i,rfl⟩
    · simp [first,twist,bracket,chart]
    · simp [twist,bracket]
    rw [P.formula]
    exact (Submodule.span (field q) (Set.range P.v)).smul_mem
      (⟨P.factor i,P.factor_mem i⟩ : field q) (Submodule.subset_span (Set.mem_range_self _))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := P.onto j
  let a : field q := ⟨P.factor i,P.factor_mem i⟩
  have ha : a≠0 := fun h => P.factor_ne i (congrArg Subtype.val h)
  apply (Submodule.smul_mem_iff _ ha).mp
  change P.factor i*P.v (P.pick i)∈ _
  rw [←P.formula]
  exact Submodule.subset_span (mem_image_of_mem _ (P.site_mem i))

theorem rank_eq : rank P.template first P.second q=r := by
  rw [rank,P.sample_span,finrank_span_eq_card P.linear,Fintype.card_fin]

theorem nonflat (hr : 0<r) : ¬Fibres.Flat P.template := by
  obtain ⟨i,_⟩ := P.onto ⟨0,hr⟩
  intro h
  have hh := P.formula i
  rw [twist,bracket_formula _ _ _ (P.external P.second_mem) (P.external (P.site_mem i)),
    h _ P.first_mem _ P.second_mem _ (P.site_mem i),mul_zero,zero_div] at hh
  exact mul_ne_zero (P.factor_ne _) (P.linear.ne_zero _) hh.symm

end Config

end Heights

end Directions.Critical.ComplexGap.Levels.Free
