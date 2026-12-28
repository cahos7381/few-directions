module

public import Directions.Conic.TypePower

/-!
# Inverse steps are related by reflection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem inverse_single (hw : ‖w‖=1) :
    affineClass (arc w n)=affineClass (arc w⁻¹ n) := by
  apply affineClass_eq_iff.mpr
  refine ⟨Symmetry.reflection 1,?_⟩
  ext x
  rw [mem_image,mem_arc]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
    exact ⟨i,hi,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,mem_arc.mpr ⟨i,hi,rfl⟩,by
    rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩

theorem inverse_paired (hw : ‖w‖=1) :
    affineClass (twinSet w (-1) p q)=affineClass (twinSet w⁻¹ (-1) p q) := by
  apply affineClass_eq_iff.mpr
  refine ⟨Symmetry.reflection 1,?_⟩
  ext x
  rw [mem_image,mem_twinSet]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨i,hi,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩
    exact .inr ⟨i,hi,by simp [Symmetry.reflection_apply one_ne_zero,conj_unit hw]⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨_,mem_twinSet.mpr (.inl ⟨i,hi,rfl⟩),by
      rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩
  exact ⟨_,mem_twinSet.mpr (.inr ⟨i,hi,rfl⟩),by simp [Symmetry.reflection_apply one_ne_zero,conj_unit hw]⟩

end Turn.Shapes

end Directions
