/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicRegular

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

namespace Plan

variable (P : Plan d n)

theorem level_count (hr : Regular x) : (Free.heights (P.points x)).card=d+1 := by
  rw [P.heights,card_image_of_injective _ hr.levels,card_univ,
    Fintype.card_option,Fintype.card_fin]

theorem geometry (hr : Regular x) : Base (P.points x) (anchor x) (P.second x) where
  ext := by
    intro w hw
    rcases P.cases hw with rfl|rfl|⟨j,rfl⟩
    · exact hr.nz none
    · exact hr.nz (some P.base)
    exact hr.nz (P.row j)
  first := P.first_mem x
  second := P.second_mem x
  distinct := fun he => (show (none : Option (Fin d))≠some P.base by simp) (hr.levels he)

theorem nonflat (hr : Regular x) (hn : 1≤n) : ¬Flat (P.points x) := by
  intro hf
  have hh := hf _ (P.first_mem x) _ (P.second_mem x) _ (P.site_mem x ⟨0,hn⟩)
  have h := (P.geometry hr).distinct.symm
  simp only [anchor,second,site,determinant,sub_self,zero_mul,pow_zero,sub_zero,
    mul_one,zero_sub,neg_eq_zero,sub_eq_zero] at hh
  exact h hh

theorem full (hi : AlgebraicIndependent ℚ x) :
    Free.Full (P.points x) (anchor x) (P.second x) (axes x) := by
  have hr := regular hi
  refine ⟨⟨P.geometry hr,Fin.pos P.base,(axis_independence hi).1,?_⟩,?_⟩
  · intro i
    rcases P.cover i with rfl|⟨j,hj⟩
    · exact ⟨_,P.second_mem x,hr.ratio (some P.base)⟩
    exact ⟨_,P.site_mem x j,by rw [site];dsimp only;rw [hj];exact hr.ratio (some i)⟩
  intro w hw
  have hh : w.2 ∈ Free.heights (P.points x) := mem_image_of_mem _ hw
  rw [P.heights] at hh
  obtain ⟨l,_,he⟩ := mem_image.mp hh
  rw [←he,hr.ratio]
  cases l with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨i,rfl⟩

end Plan


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
