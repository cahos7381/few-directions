module

public import Directions.NearMinimum.RateRowsRoots

/-!
# A small set representing every residue by distinct summands
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

theorem cyc_gen (hh : 0<h) : ∃ z : ℂˣ, IsPrimitiveRoot z h := by
  have ht := isPrimitiveRoot_exp h hh.ne'
  exact ⟨Units.mk0 _ (ht.ne_zero hh.ne'),IsPrimitiveRoot.coe_units_iff.mp ht⟩

theorem cyc_index (hh : 0<h) (hz : IsPrimitiveRoot z h) (i : ℕ) : z^i∈cyc h := by
  rw [cyc_mem hh,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]

theorem all_indices (hh : 0<h) (hz : IsPrimitiveRoot z h) :
    (range h).image (z ^ ·)=cyc h := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => cyc_index hh hz i)
  rw [cyc_card hh,card_image_of_injOn (fun _ h _ h' => hz.pow_inj (mem_range.mp h)
    (mem_range.mp h')),card_range]

def basicIndices (h : ℕ) : Finset ℕ :=
  insert (h-1) (range 3 ∪ (range ((h-1)/3)).image (fun j => 3*(j+1)))

theorem basic_size (hs : 8≤s) (hh : h≤2*s-1) : (basicIndices h).card ≤ s := by
  unfold basicIndices
  apply (card_insert_le _ _).trans
  apply le_trans (Nat.add_le_add_right (card_union_le ..) _)
  have ht := card_image_le (s:=range ((h-1)/3)) (f:=fun j => 3*(j+1))
  rw [card_range] at ht
  rw [card_range]
  omega

theorem basis (hs : 8≤s) (hl : s≤h) (hu : h<2*s) :
    ∃ Y⊆cyc h, Y.card=s ∧ cyc h ⊆ restricted Y := by
  have hp : 0<h := by omega
  obtain ⟨z,hz⟩ := cyc_gen hp
  have hb : (basicIndices h).image (z ^ ·) ⊆ cyc h :=
    image_subset_iff.mpr fun i _ => cyc_index hp hz i
  obtain ⟨Y,hY,hy,hc⟩ := exists_subsuperset_card_eq hb
    (card_image_le.trans (basic_size hs (by omega))) (by rwa [cyc_card hp])
  have h₁ {i} (hi : i<3) : z^i∈Y := hY (mem_image_of_mem _
    (mem_insert_of_mem (mem_union_left _ (mem_range.mpr hi))))
  refine ⟨Y,hy,hc,?_⟩
  intro v hv
  rw [←all_indices hp hz] at hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have hi' := mem_range.mp hi
  by_cases he : i=0
  · subst i
    have ha : z^(h-1)∈Y := hY (mem_image_of_mem _ (mem_insert_self ..))
    refine mem_restricted.mpr ⟨_,ha,_,h₁ (by decide : 1<3),
      fun he => ?_,?_⟩
    · have := hz.pow_inj (by omega : h-1<h) (by omega : 1<h) he
      omega
    rw [←pow_add,Nat.sub_add_cancel hp,hz.pow_eq_one,pow_zero]
  have hm : z^(i%3) ∈ Y := h₁ (Nat.mod_lt i (by decide))
  have ht : z^(3*(i/3))∈Y := by
    by_cases hq : i/3=0
    · rw [hq,mul_zero];exact h₁ (by decide)
    apply hY
    apply mem_image_of_mem
    apply mem_insert_of_mem
    apply mem_union_right
    exact mem_image.mpr ⟨i/3-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega)]⟩
  exact mem_restricted.mpr ⟨_,hm,_,ht,fun heq =>
    (by have := hz.pow_inj (by omega : i%3<h) (by omega : 3*(i/3)<h) heq;omega),
    by rw [←pow_add,Nat.mod_add_div]⟩

end CompleteViews.Rates

end Directions
