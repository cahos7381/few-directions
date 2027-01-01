/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedPack

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Consecutive shifts in a quotient. The joint enlargement costs
only the number of shifts after the first times the one-step loss. -/

open Fibres Real

variable {A : Finset ℂ} {b e : ℕ} {t : ℂ} {H J : AddSubgroup ℂ}

def run (A : Finset ℂ) (t : ℂ) (b : ℕ) :=
  A ∪ (range (b-1)).biUnion fun i => (ends A t).image (fun y => y+(i:ℂ)*t)

theorem mem_run {x : ℂ} {i : ℕ} (hx : x∈A) (hi : i∈range b) :
    x+(i:ℂ)*t∈run A t b := by
  rw [mem_range] at hi
  induction i generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact mem_union_left _ hx
  | succ i ih =>
    have he : x+((i+1:ℕ):ℂ)*t=x+t+(i:ℂ)*t := by push_cast;ring
    rw [he]
    by_cases hu : x+t∈A
    · exact ih hu (by omega)
    have hm : x+t∈ends A t := mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hu⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_image_of_mem _ hm⟩)

theorem run_card (h : Step A e t) (b : ℕ) :
    (run A t b).card≤A.card+(b-1)*e := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
  calc
    _ ≤ ∑ _i∈range (b-1), e := sum_le_sum fun _ _ => card_image_le.trans h.2
    _ = _ := by simp

theorem interval_deficit (hb : 1≤b)
    (h : Representatives (range b) (fun i => (i:ℂ)*t) H J) (hs : Step A e t) :
    (∑ x∈A, max (log b-(log (size A H x)-log (size A J x))) 0)
      ≤ ((b-1 : ℕ):ℝ) * e := by
  have hu := h.loss (nonempty_range_iff.mpr (by omega)) (B:=run A t b)
    subset_union_left (fun _ hx _ hi => mem_run hx hi)
  rw [card_range] at hu
  refine hu.trans ?_
  rw [sub_le_iff_le_add,add_comm]
  exact_mod_cast run_card hs b

end Directions.Critical.ComplexGap.Mixed
