/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealScene

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Parameters

variable {d r : ℕ} (P : Parameters d r)

/-! The commutator samples are nonzero scalar multiples of the chosen
basis vectors at all non-base heights. -/

def factor (i : Fin d) : ℂ := (1-P.q P.base)*P.q i*P.quad (P.height i)

theorem factor_mem (i : Fin d) : P.factor i∈field P.q :=
  mul_mem (mul_mem (sub_mem (one_mem _) (P.q_mem _)) (P.q_mem i)) (P.quad_mem i)

theorem factor_ne {i : Fin d} (hi : i≠P.base) : P.factor i≠0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (P.one_ne _).symm) (P.nonzero i)) (P.quad_ne hi)

theorem formula (i : Fin d) :
    twist origin (P.point P.base) (P.point i) = P.factor i*P.v (P.pick i) := by
  rw [twist,bracket,chart,chart]
  dsimp only
  rw [P.ratio,P.ratio,P.point_base,factor]
  change (P.q P.base-1)*(0-P.quad (P.height i)*P.v (P.pick i)*P.q i)-
    (P.q i-1)*(0-0*P.q P.base)=_
  ring

theorem sample_span :
    Submodule.span (field P.q) (samples P.scene origin (P.point P.base):Set ℂ) =
      Submodule.span (field P.q) (Set.range P.v) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases P.mem_scene.mp hz with rfl|⟨i,rfl⟩
    · simp [origin,twist,bracket,chart]
    rw [P.formula]
    exact (Submodule.span (field P.q) (Set.range P.v)).smul_mem
      (⟨P.factor i,P.factor_mem i⟩ : field P.q) (Submodule.subset_span (Set.mem_range_self _))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi,rfl⟩ := P.covers j
  let a : field P.q := ⟨P.factor i,P.factor_mem i⟩
  have ha : a≠0 := fun h => P.factor_ne hi (congrArg Subtype.val h)
  apply (Submodule.smul_mem_iff _ ha).mp
  change P.factor i*P.v (P.pick i)∈ _
  rw [←P.formula]
  exact Submodule.subset_span (mem_image_of_mem _ (P.point_mem i))

theorem rank_eq : rank P.scene origin (P.point P.base) P.q=r := by
  rw [rank,P.sample_span,finrank_span_eq_card P.linear,Fintype.card_fin]

end Parameters

end Directions.Critical.ComplexGap.Levels.Free
