/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionRead

public import Directions.Margin.Turn28Limits

/-!
# One fixed generic frame and its quarter turn cover every pair
-/

@[expose] public section
noncomputable section
open Finset Function Filter MeasureTheory Complex
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Turn28

variable {P : Finset ℂ} {x y : ℂ} {u : ℂ}

def pairs (P : Finset ℂ) :=
  P.offDiag.filter fun p => |p.2.im-p.1.im| ≤ |p.2.re-p.1.re|

def Wide (P : Finset ℂ) : Prop := P.card*(P.card-1) ≤ 2*(pairs P).card

theorem pair_iff (hp : Clean P) : (x,y) ∈ pairs P ↔
    x ∈ P ∧ y ∈ P ∧ x ≠ y ∧ |slope x y| ≤ 1 := by
  simp only [pairs,mem_filter,mem_offDiag]
  rw [and_assoc,and_assoc]
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro hn
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hn) with h|h
  · rw [slope_eq h,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr h).ne'),one_mul]
  rw [slope_symm,slope_eq h,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr h).ne'),one_mul,
    abs_sub_comm x.im,abs_sub_comm x.re]

theorem quarter (P : Finset ℂ) :
    (P.offDiag \ pairs P).card ≤ (pairs (push I P)).card := by
  apply card_le_card_of_injOn (fun z : ℂ × ℂ => (I*z.1,I*z.2))
  · rintro ⟨x,y⟩ hh
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hh
    obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hm
    have hs : ¬|y.im-x.im| ≤ |y.re-x.re| := fun h => hn (mem_filter.mpr ⟨hm,h⟩)
    apply mem_filter.mpr
    refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,
      (Turn28.injective norm_I).ne he⟩,?_⟩
    simp only [I_mul_re,I_mul_im,neg_sub_neg,abs_sub_comm x.im]
    exact (lt_of_not_ge hs).le
  intro z _ w _ he
  exact Prod.ext ((Turn28.injective norm_I) (congrArg Prod.fst he))
    ((Turn28.injective norm_I) (congrArg Prod.snd he))

theorem two_charts (P : Finset ℂ) : Wide P ∨ Wide (push I P) := by
  have he := card_sdiff_add_card_eq_card (show pairs P ⊆ P.offDiag from filter_subset ..)
  have hh := quarter P
  unfold Wide
  rw [Turn28.card norm_I,Nat.mul_sub,Nat.mul_one]
  rw [offDiag_card] at he
  omega

theorem push_mul (u v : ℂ) (P : Finset ℂ) : push (u*v) P = push u (push v P) := by
  simp only [push,image_image,Function.comp_def,mul_assoc]

theorem clean_push (hu : ‖u‖ = 1) (hn : ∀ d ∈ codes P, u^2 * d ≠ -1) :
    Clean (push u P) := by
  refine ⟨?_⟩
  intro x hx y hy he
  by_contra h
  have hm := code_sub_mem (P := push u P) hx hy h
  rw [codes_push hu] at hm
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hm
  apply hn d hd
  rw [hd',code_eq_neg_one_iff (sub_ne_zero.mpr h),sub_re,he,sub_self]

theorem common_axes (S : ℕ → Finset ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ n,
      Clean (push u (S n)) ∧ Clean (push (I*u) (S n)) := by
  let Q := fun n => S n ∪ push I (S n)
  obtain ⟨u,hu,h,_⟩ := Turn28.choose Q 0
  refine ⟨u,hu,?_⟩
  intro n
  constructor
  · exact clean_push hu (fun d hd =>
      h n d (codes_mono (show S n ⊆ Q n from subset_union_left) hd))
  rw [mul_comm I u,push_mul]
  exact clean_push hu (fun d hd =>
    h n d (codes_mono (show push I (S n) ⊆ Q n from subset_union_right) hd))

theorem rotate_once (P : Finset ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Clean (push u P) ∧ Wide (push u P) := by
  obtain ⟨u,hu,h⟩ := common_axes (fun _ => P)
  rcases two_charts (push u P) with ha|ha
  · exact ⟨u,hu,(h 0).1,ha⟩
  exact ⟨I*u,by rw [norm_mul,norm_I,hu,one_mul],(h 0).2,by rwa [push_mul]⟩

end Directions.BandGap.Lift.Rank.Projection

