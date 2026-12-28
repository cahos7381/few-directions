module

public import Directions.Occupancy.Burnside

/-!
# Counting invariant subsets of a permutation with equal cycle lengths

A fixed t-subset is a union of t/d cycles when d divides t. This proof
works for an injective self-map on any ambient type, restricted to a finite set.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Cycles

variable {α : Type*} [DecidableEq α] {X D : Finset α} {x y : α} {F : α → α} {d t : ℕ}

structure Uniform (X : Finset α) (F : α → α) (d : ℕ) : Prop where
  pos : 0 < d
  inj : Function.Injective F
  maps : ∀ x ∈ X, F x ∈ X
  period : ∀ x ∈ X, Function.IsPeriodicPt F d x
  distinct : ∀ x ∈ X, Set.InjOn (fun k : ℕ => F^[k] x) (range d)

def cycle (F : α → α) (d : ℕ) (x : α) : Finset α :=
  (range d).image (fun k => F^[k] x)

def blocks (X : Finset α) (F : α → α) (d : ℕ) := X.image (cycle F d)

def count (n t d : ℕ) : ℕ :=
  if d ∣ t then (n / d).choose (t / d) else 0

namespace Uniform

variable (u : Uniform X F d) {B : Finset (Finset α)} {C : Finset α}
include u

theorem card_cycle (hx : x ∈ X) : (cycle F d x).card = d := by
  rw [cycle, card_image_of_injOn (u.distinct x hx), card_range]

theorem mem_cycle (hx : x ∈ X) (k : ℕ) : F^[k] x ∈ cycle F d x :=
  mem_image.mpr ⟨k % d, mem_range.mpr (Nat.mod_lt _ u.pos), (u.period x hx).iterate_mod_apply k⟩

theorem self_mem (hx : x ∈ X) : x ∈ cycle F d x := u.mem_cycle hx 0

omit [DecidableEq α] in
theorem iter_mem (hx : x ∈ X) (k : ℕ) : F^[k] x ∈ X := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact u.maps _ ih

theorem cycle_subset (hx : x ∈ X) : cycle F d x ⊆ X := by
  intro y hy
  obtain ⟨k, _, rfl⟩ := mem_image.mp hy
  exact u.iter_mem hx k

theorem same_cycle (hx : x ∈ X) (hy : y ∈ cycle F d x) : cycle F d y = cycle F d x := by
  have hy' := u.cycle_subset hx hy
  apply eq_of_subset_of_card_le _ (by rw [u.card_cycle hx, u.card_cycle hy'])
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  rw [← Function.iterate_add_apply]
  exact u.mem_cycle hx _

theorem block_of_member (hc : C ∈ blocks X F d) (hx : x ∈ C) :
    x ∈ X ∧ cycle F d x = C := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
  exact ⟨u.cycle_subset hy hx, u.same_cycle hy hx⟩

theorem card_union (hb : B ⊆ blocks X F d) : (B.biUnion id).card = B.card * d := by
  have hp : (B : Set (Finset α)).PairwiseDisjoint id := by
    rw [Finset.pairwiseDisjoint_iff]
    intro C hc D hd he
    obtain ⟨x, hx⟩ := he
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    exact (u.block_of_member (hb hc) hx).2.symm.trans (u.block_of_member (hb hd) hy).2
  rw [card_biUnion hp]
  apply sum_const_nat
  intro C hc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hb hc)
  exact u.card_cycle hx

theorem image_union (hb : B ⊆ blocks X F d) : (B.biUnion id).image (cycle F d) = B := by
  ext C
  constructor
  · intro hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    obtain ⟨D, hd, hx⟩ := mem_biUnion.mp hx
    rwa [(u.block_of_member (hb hd) hx).2]
  · intro hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hb hc)
    exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨_, hc, u.self_mem hx⟩, rfl⟩

theorem union_image (hs : D ⊆ X) (hf : ∀ x ∈ D, F x ∈ D) :
    (D.image (cycle F d)).biUnion id = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨C, hc, hx⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    suffices hall : ∀ l : ℕ, F^[l] y ∈ D from hall k
    intro l
    induction l with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  · intro hx
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, u.self_mem (hs hx)⟩

theorem union_fixed (hb : B ⊆ blocks X F d) :
    B.biUnion id ⊆ X ∧ (B.biUnion id).image F = B.biUnion id := by
  constructor
  · intro x hx
    obtain ⟨C, hc, hx⟩ := mem_biUnion.mp hx
    exact (u.block_of_member (hb hc) hx).1
  · apply eq_of_subset_of_card_le _ (card_image_of_injective _ u.inj).ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨C, hc, hy⟩ := mem_biUnion.mp hy
    obtain ⟨hy', he⟩ := u.block_of_member (hb hc) hy
    exact mem_biUnion.mpr ⟨C, hc, by rw [← he]; exact u.mem_cycle hy' 1⟩

theorem card_blocks : (blocks X F d).card = X.card / d := by
  have he := u.card_union (Subset.refl (blocks X F d))
  rw [blocks, u.union_image (Subset.refl _) u.maps] at he
  rw [he, Nat.mul_div_cancel _ u.pos]
  rfl

theorem card_subblocks (hs : D ⊆ X) (hf : D.image F = D) :
    D.card = (D.image (cycle F d)).card * d := by
  have he := u.card_union (show D.image (cycle F d) ⊆ blocks X F d from image_mono _ hs)
  have ha : ∀ x ∈ D, F x ∈ D := fun x hx => hf ▸ mem_image_of_mem F hx
  rwa [u.union_image hs ha] at he

theorem fixed_count (t : ℕ) :
    ((powersetCard t X).filter (fun D => D.image F = D)).card = count X.card t d := by
  unfold count
  split_ifs with ht
  · rw [← u.card_blocks, ← card_powersetCard]
    symm
    refine card_bij' (fun B _ => B.biUnion id) (fun D _ => D.image (cycle F d)) ?_ ?_ ?_ ?_
    · intro B hb
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hb
      obtain ⟨hu, hf⟩ := u.union_fixed hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hu, by rw [u.card_union hs, hc, Nat.div_mul_cancel ht]⟩, hf⟩
    · intro D hd
      obtain ⟨hd, hf⟩ := mem_filter.mp hd
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hd
      apply mem_powersetCard.mpr
      refine ⟨image_mono _ hs, ?_⟩
      rw [← hc, u.card_subblocks hs hf, Nat.mul_div_cancel _ u.pos]
    · intro B hb
      exact u.image_union (mem_powersetCard.mp hb).1
    · intro D hd
      obtain ⟨hd, hf⟩ := mem_filter.mp hd
      exact u.union_image (mem_powersetCard.mp hd).1 fun x hx => hf ▸ mem_image_of_mem F hx
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro D hd
    obtain ⟨hd, hf⟩ := mem_filter.mp hd
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hd
    apply ht
    rw [← hc, u.card_subblocks hs hf]
    exact dvd_mul_left _ _

end Uniform

end Cycles
end Directions
