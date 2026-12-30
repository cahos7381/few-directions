module

public import Addenda.Limits.PackWalk

/-!
# Splitting subsets by the largest exponent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def prefixSet (z : ℂ) (n : ℕ) := (range n).image (z^·)

theorem prefix_eq (hh : 0 < h) (hz : IsPrimitiveRoot z h) : prefixSet z h = roots h := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    rw [mem_roots hh,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hi : Set.InjOn (z^·) ↑(range h) :=
    fun _ hi _ hj => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj)
  rw [prefixSet,card_image_of_injOn hi,card_range,card_roots hh]

theorem add_last (hx : x ∉ A) (k : ℕ) (f : Finset ℂ → ℕ) :
    ∑ X ∈ powersetCard (k+1) (insert x A), f X =
    ∑ X ∈ powersetCard (k+1) A, f X + ∑ X ∈ powersetCard k A, f (insert x X) := by
  have ht {k : ℕ} {X : Finset ℂ} (h : X ∈ powersetCard k A) : x ∉ X :=
    fun he => hx ((mem_powersetCard.mp h).1 he)
  have hd : Disjoint (powersetCard (k+1) A) ((powersetCard k A).image (insert x)) := by
    apply disjoint_left.mpr
    intro X he hi
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hi
    exact ht he (mem_insert_self ..)
  have hi : Set.InjOn (fun X : Finset ℂ => insert x X) ↑(powersetCard k A) := by
    intro X hX Y hY he
    have hh := congrArg (fun U : Finset ℂ => U.erase x) he
    simpa [ht hX,ht hY] using hh
  rw [powersetCard_succ_insert hx,sum_union hd,sum_image hi]

theorem by_max (hz : IsPrimitiveRoot z h) (hn : n ≤ h) (k : ℕ) (f : Finset ℂ → ℕ) :
    ∑ X ∈ powersetCard (k+1) (prefixSet z n), f X =
    ∑ j ∈ range n, ∑ X ∈ powersetCard k (prefixSet z j), f (insert (z^j) X) := by
  induction n with
  | zero => simp [prefixSet]
  | succ n ih =>
    have hx : z^n ∉ prefixSet z n := by
      intro he
      obtain ⟨j,hj,hv⟩ := mem_image.mp he
      exact (mem_range.mp hj).ne (hz.pow_inj (by have := mem_range.mp hj;omega) hn hv)
    have he : prefixSet z (n+1) = insert (z^n) (prefixSet z n) := by
      rw [prefixSet,prefixSet,range_add_one,image_insert]
    rw [he,add_last hx,sum_range_succ,ih (by omega)]


theorem four_indices (hh : 0 < h) (hz : IsPrimitiveRoot z h) (f : Finset ℂ → ℕ) :
    (∑ X ∈ powersetCard 4 (roots h), f X) =
    ∑ l ∈ range h, ∑ k ∈ range l, ∑ j ∈ range k, ∑ i ∈ range j, f (quad z i j k l) := by
  rw [←prefix_eq hh hz,by_max hz (le_refl h) 3]
  refine sum_congr rfl fun l hl => ?_
  have hl := (mem_range.mp hl).le
  rw [by_max hz hl 2]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_range.mp hk).le.trans hl
  rw [by_max hz hk 1]
  refine sum_congr rfl fun j hj => ?_
  rw [by_max hz ((mem_range.mp hj).le.trans hk) 0]
  refine sum_congr rfl fun i hi => ?_
  rw [powersetCard_zero,sum_singleton]
  congr 1
  ext w
  simp [quad]
  tauto

theorem scan_eq (q : Spec h t) : scan h t = table h := by
  let z := Apex.edge h
  have hz : IsPrimitiveRoot z h := Apex.edge_root q.pos
  have he : ((powersetCard 4 (roots h)).filter fun X => X ∈ tests (roots h) z) =
      tests (roots h) z := by
    ext X
    rw [mem_filter,mem_powersetCard,mem_tests]
    tauto
  rw [table,ite_eq_right q.pos.ne',←he,card_filter,four_indices q.pos hz,sum_eq]
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => sum_congr rfl fun j hj =>
    sum_congr rfl fun i hi => ?_
  simp only [accepted q hz (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)]

end Packing
end Triple

end Trace

end Directions
