module

public import Lift30.Background.Supports.TripodBridge

/-!
# Recover the extra indices in increasing order from an arbitrary configuration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Three

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem residual (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S⊆roots N) (ha : arc g t⊆S) (hc : S.card=t+k) :
    ∃ A : Finset ℕ, (∀ i∈A, t≤ i ∧ i<N) ∧ A.card=k ∧ S=(A∪range t).image (g^·) := by
  let _ : NeZero N := ⟨hp.ne'⟩
  let R := S \ arc g t
  let A := (range N).filter fun i => g^i∈R
  have he : A.image (g^·)=R := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hi => (mem_filter.mp hi).2) ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hg.eq_pow_of_pow_eq_one
      ((mem_roots hp).mp (hs (mem_sdiff.mp hx).1))
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hx⟩,rfl⟩
  have ht := card_le_card hs
  rw [card_roots hp] at ht
  refine ⟨A,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact ⟨le_of_not_gt fun h => (mem_sdiff.mp hh).2 (mem_arc.mpr ⟨i,h,rfl⟩),mem_range.mp hi⟩
  · rw [←card_image_of_injOn (s:=A) (hg.injOn_pow.mono (filter_subset ..)),he,
      show R=S \ arc g t from rfl,card_sdiff_of_subset ha,size_arc hg (by omega),hc]
    omega
  rw [image_union,he]
  exact (sdiff_union_of_subset ha).symm

theorem sorted_three (hc : A.card=3) : ∃ a b c, a<b ∧ b<c ∧ A={c,b,a} := by
  have hh : A.Nonempty := card_pos.mp (by omega)
  let c := A.max' hh
  have hv : c∈A := max'_mem ..
  have hm (i) (hi : i∈A.erase c) : i < c :=
    lt_of_le_of_ne (le_max' A _ (mem_erase.mp hi).2) (mem_erase.mp hi).1
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp
    (show (A.erase c).card=2 by rw [card_erase_of_mem hv,hc])
  have ha := hm a (by simp [he])
  have hb := hm b (by simp [he])
  have hf := insert_erase hv
  rw [he] at hf
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨a,b,c,h,hb,by rw [pair_comm b a];exact hf.symm⟩
  exact ⟨b,a,c,h,ha,hf.symm⟩

theorem extract (ht : 3≤t) (hN : 2*t+3≤N) (hg : IsPrimitiveRoot g N)
    (hs : S⊆roots N) (ha : arc g t⊆S) (hc : S.card=t+3) :
    ∃ a b c, Frame N t a b c ∧ S=sample g t a b c := by
  obtain ⟨A,h,hc',he⟩ := residual (by omega) hg hs ha hc
  obtain ⟨a,b,c,hb,hc,rfl⟩ := sorted_three hc'
  refine ⟨a,b,c,⟨ht,hN,(h _ (by simp : a∈({c,b,a} : Finset ℕ))).1,hb,hc,
    (h _ (mem_insert_self ..)).2⟩,?_⟩
  simpa [sample,indices,shape] using he

end Turn.Three

end Directions
