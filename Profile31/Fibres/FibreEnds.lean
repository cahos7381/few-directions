/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreChain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! An exposed end exists in each occupied coset of a translation. -/

variable {A B S : Finset ℂ} {H : AddSubgroup ℂ} {x t : ℂ}

def ends (B : Finset ℂ) (t : ℂ) := B.image (·+t) \ B

theorem endpoint (hx : x∈B) (ht : t∈H) (hn : t≠0) :
    ∃ y∈ends B t, y-x∈H := by
  by_contra! h
  let U := cell B H x
  have hs : U.image (·+t) ⊆ U := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hm := H.add_mem (member.mp hy).2 ht
    rw [sub_add_eq_add_sub] at hm
    refine member.mpr ⟨?_,hm⟩
    by_contra hh
    exact h _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (member.mp hy).1,hh⟩) hm
  have hi : Function.Injective (fun z : ℂ => z+t) := fun _ _ he => add_right_cancel he
  have he := eq_of_subset_of_card_le hs (card_image_of_injective _ hi).ge
  have hv := congrArg (fun V : Finset ℂ => ∑ z∈V, z) he
  change (∑ z∈U.image (·+t), z) = ∑ z∈U, z at hv
  rw [sum_image hi.injOn,sum_add_distrib,sum_const,nsmul_eq_mul,add_eq_left] at hv
  have hp : (U.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,cell_self H hx⟩).ne'
  exact (mul_ne_zero hp hn) hv

theorem unit_fibre (A : Finset ℂ) (H : AddSubgroup ℂ) (y : ℂ) :
    ∑ x∈cell A H y, 1/size A H x ≤ 1 := by
  calc
    _ = ∑ _x∈cell A H y, 1/size A H y := by
      refine sum_congr rfl fun x hx => ?_
      unfold size
      rw [same_cell A (member.mp hx).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,size,←mul_div_assoc,mul_one]
      by_cases h : (cell A H y).card=0
      · simp [h]
      rw [div_self (Nat.cast_ne_zero.mpr h)]

theorem end_count (ha : S ⊆ A) (hb : S ⊆ B) (ht : t∈H) (hn : t≠0) :
    ∑ x∈S, 1/size A H x ≤ ((ends B t).card:ℝ) := by
  let f (x y : ℂ) : ℝ := if x∈cell A H y then 1/size A H x else 0
  have hp (x y : ℂ) : 0≤f x y := by
    unfold f
    split
    · exact div_nonneg zero_le_one (size_nonneg _ _ _)
    exact le_rfl
  calc
    _ ≤ ∑ x∈S, ∑ y∈ends B t, f x y := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨y,hy,hh⟩ := endpoint (hb hx) ht hn
      have hs : x∈cell A H y := member.mpr ⟨ha hx,by simpa using H.neg_mem hh⟩
      simpa only [f,hs,ite_true] using single_le_sum (f:=f x) (fun z _ => hp x z) hy
    _ ≤ ∑ x∈A, ∑ y∈ends B t, f x y :=
      sum_le_sum_of_subset_of_nonneg ha fun x _ _ => sum_nonneg fun y _ => hp x y
    _ = ∑ y∈ends B t, ∑ x∈A, f x y := sum_comm
    _ ≤ ∑ _y∈ends B t, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      have hs : A.filter (· ∈ cell A H y) = cell A H y := by
        ext x
        simp [member]
      unfold f
      rw [←sum_filter,hs]
      exact unit_fibre _ _ _
    _ = _ := by simp

end Fibres

end ComplexGap

end Directions.Critical
