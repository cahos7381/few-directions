module

public import Lift30.Background.Supports.RootTileUnits

/-!
# The tile consists of the origin and all signed pairs from different coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
variable {v : Grid r} {z x y : Multiplicative (Grid r)} {t u : Label r}
theorem product_one (hn : 0<r) : (1:Multiplicative (Grid r))∈restricted (tips r) := by
  let i : Fin r := ⟨0,hn⟩
  have hi : (tip (i,false))⁻¹∈tips r := by rw [←tip_neg];exact tip_mem _
  exact mem_restricted.mpr ⟨_,tip_mem _,_,hi,tip_ninv _,mul_inv_cancel _⟩

theorem index_ne (hne : tip t≠tip u) (hn : tip t*tip u≠1) : t.1≠u.1 := by
  rcases t with ⟨i,b⟩
  rcases u with ⟨j,c⟩
  change i≠j
  rintro rfl
  have hv : c=!b := by cases b <;> cases c <;> first | rfl | exact (hne rfl).elim
  exact hn (by rw [hv,tip_neg,mul_inv_cancel])

theorem tile_iff (hn : 0<r) :
    v∈tile r ↔ v=0 ∨ ∃ (i j : Fin r) (b c : Bool), i≠j ∧ v=unitVec i b+unitVec j c := by
  constructor
  · intro hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    by_cases he : z=1
    · subst z;exact Or.inl rfl
    obtain ⟨a,ha,b,hb,hh,rfl⟩ := mem_restricted.mp hz
    obtain ⟨t,-,rfl⟩ := mem_image.mp ha
    obtain ⟨u,-,rfl⟩ := mem_image.mp hb
    exact Or.inr ⟨_,_,_,_,index_ne hh he,rfl⟩
  rintro (rfl|⟨i,j,b,c,hi,rfl⟩)
  · exact mem_image.mpr ⟨_,product_one hn,rfl⟩
  exact mem_image.mpr ⟨_,mul_mem_restricted (tip_mem (i,b)) (tip_mem (j,c))
    (fun h => hi (congrArg Prod.fst (tip_inj h))),rfl⟩

theorem unit_sum (i : Fin r) (b : Bool) : (∑ j, unitVec i b j)=sign b := by
  simp [unitVec,Pi.single_apply]

theorem tile_sub (hn : 0<r) (hv : v∈tile r) : v∈evenGrid r := by
  rcases (tile_iff hn).mp hv with rfl|⟨i,j,b,c,-,rfl⟩
  · exact AddSubgroup.zero_mem _
  rw [even_iff]
  simp only [Pi.add_apply,sum_add_distrib,unit_sum]
  cases b <;> cases c <;> decide

end Shell

end Directions
