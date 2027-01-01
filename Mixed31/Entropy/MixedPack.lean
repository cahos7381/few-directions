/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelDeficit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Packing translates of each fine fibre inside an enlarged coarse
fibre. The representatives may occupy any subset of quotient classes. -/

open Fibres Real

variable {I : Type*} {S : Finset I} {f : I → ℂ} {A B : Finset ℂ} {H J : AddSubgroup ℂ}

structure Representatives (S : Finset I) (f : I → ℂ) (H J : AddSubgroup ℂ) : Prop where
  nested : J≤H
  inside : ∀ i∈S, f i∈H
  unique : ∀ i∈S, ∀ j∈S, f i-f j∈J → i=j

theorem Representatives.pack (h : Representatives S f H J)
    (hc : ∀ y∈A, ∀ i∈S, y+f i∈B) (x : ℂ) :
    (S.card:ℝ)*size A J x≤size B H x := by
  let F : I × ℂ → ℂ := fun p => p.2+f p.1
  have hm : Set.MapsTo F ↑(S ×ˢ cell A J x) ↑(cell B H x) := by
    rintro ⟨i,y⟩ hy
    obtain ⟨hi,hy⟩ := mem_product.mp hy
    obtain ⟨hy,hy'⟩ := member.mp hy
    refine member.mpr ⟨hc y hy i hi,?_⟩
    change y+f i-x∈H
    rw [add_sub_right_comm]
    exact H.add_mem (h.nested hy') (h.inside _ hi)
  have hu : Set.InjOn F ↑(S ×ˢ cell A J x) := by
    rintro ⟨i,y⟩ hy ⟨j,z⟩ hz he
    obtain ⟨hi,hy⟩ := mem_product.mp hy
    obtain ⟨hj,hz⟩ := mem_product.mp hz
    change y+f i=z+f j at he
    have hd : f i-f j=(z-x)-(y-x) := by linear_combination he
    have hh : i=j := h.unique i hi j hj (hd.symm ▸ J.sub_mem (member.mp hz).2 (member.mp hy).2)
    subst j
    exact Prod.ext rfl (add_right_cancel he)
  have hl := card_le_card_of_injOn F hm hu
  rw [card_product] at hl
  unfold size
  exact_mod_cast hl

theorem Representatives.loss (h : Representatives S f H J) (hs : S.Nonempty)
    (ha : A⊆B) (hc : ∀ y∈A, ∀ i∈S, y+f i∈B) :
    (∑ x∈A, max (log S.card-(log (size A H x)-log (size A J x))) 0)
      ≤(B.card:ℝ)-A.card := by
  refine le_trans (sum_le_sum fun x hx => ?_) (Label.log_gain ha H)
  have hp : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hs
  have hq := size_pos J hx
  have hu := log_le_log (mul_pos hp hq) (h.pack hc x)
  rw [log_mul hp.ne' hq.ne'] at hu
  exact max_le (by linarith only [hu])
    (sub_nonneg.mpr (log_le_log (size_pos H hx) (Label.size_mono ha H x)))

theorem Representatives.sum_ends (h : Representatives S f H J) (hs : S.Nonempty) (A : Finset ℂ) :
    (∑ x∈A, max (log S.card-(log (size A H x)-log (size A J x))) 0)
      ≤ ∑ i∈S, ((ends A (f i)).card:ℝ) := by
  let E := S.biUnion fun i => ends A (f i)
  have hc : ∀ y∈A, ∀ i∈S, y+f i∈A∪E := by
    intro y hy i hi
    by_cases hu : y+f i∈A
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,
      mem_sdiff.mpr ⟨mem_image_of_mem _ hy,hu⟩⟩)
  refine (h.loss hs subset_union_left hc).trans ?_
  have hu : E.card ≤ ∑ i∈S, (ends A (f i)).card := card_biUnion_le
  rw [sub_le_iff_le_add,add_comm,←Nat.cast_sum]
  exact_mod_cast ((card_union_le A E).trans (Nat.add_le_add_left hu A.card))

end Directions.Critical.ComplexGap.Mixed
