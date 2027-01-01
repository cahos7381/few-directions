/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexTower.CGTower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! A common shift of the digit seed separates all layers of one block.
The shift may also avoid any prescribed finite set. -/

open Tower

variable {q t x : ℂ} {Y A : Finset ℂ} {i j n H : ℕ}

def block (q : ℂ) (Y : Finset ℂ) (n : ℕ) (t : ℂ) :=
  layers q (Y.image (·+t)) n

theorem mem_block : x ∈ block q Y n t ↔ ∃ j < n, ∃ y ∈ Y, (y+t)/q^j = x := by
  rw [block,mem_layers]
  constructor
  · rintro ⟨j,hj,z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨j,hj,y,hy,rfl⟩
  rintro ⟨j,hj,y,hy,rfl⟩
  exact ⟨j,hj,_,mem_image_of_mem _ hy,rfl⟩

theorem separate (hq : 1 < ‖q‖) (Y A : Finset ℂ) (n : ℕ) :
    ∃ t : ℂ, (block q Y n t).card = n*Y.card ∧ Disjoint A (block q Y n t) := by
  have hn : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  let S := range n ×ˢ Y
  let collide (p : (ℕ × ℂ) × (ℕ × ℂ)) :=
    (p.2.2*q^p.1.1-p.1.2*q^p.2.1)/(q^p.2.1-q^p.1.1)
  let hit (p : (ℕ × ℂ) × ℂ) := p.2*q^p.1.1-p.1.2
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image collide ∪ (S ×ˢ A).image hit)
  let f (p : ℕ × ℂ) := (p.2+t)/q^p.1
  have he : block q Y n t = S.image f := by
    ext x
    rw [mem_block,mem_image]
    constructor
    · rintro ⟨j,hj,y,hy,rfl⟩
      exact ⟨(j,y),mem_product.mpr ⟨mem_range.mpr hj,hy⟩,rfl⟩
    rintro ⟨⟨j,y⟩,hm,rfl⟩
    obtain ⟨hj,hy⟩ := mem_product.mp hm
    exact ⟨j,mem_range.mp hj,y,hy,rfl⟩
  have hi : Set.InjOn f ↑S := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy heq
    change (x+t)/q^i = (y+t)/q^j at heq
    by_cases hij : i=j
    · subst j
      have h := add_right_cancel ((div_left_inj₀ (pow_ne_zero _ hn)).mp heq)
      rw [h]
    have hp : q^j ≠ q^i := by
      intro h
      have h' := congrArg norm h
      rw [norm_pow,norm_pow] at h'
      exact hij ((pow_right_strictMono₀ hq).injective h'.symm)
    apply False.elim
    apply ht
    apply mem_union_left
    refine mem_image.mpr ⟨((i,x),(j,y)),mem_product.mpr ⟨hx,hy⟩,?_⟩
    change (y*q^i-x*q^j)/(q^j-q^i) = t
    rw [div_eq_iff (sub_ne_zero.mpr hp)]
    linear_combination - (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)).mp heq
  refine ⟨t,?_,?_⟩
  · rw [he,card_image_of_injOn hi]
    simp [S]
  rw [he,disjoint_left]
  intro a ha hm
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hm
  apply ht
  apply mem_union_right
  refine mem_image.mpr ⟨((i,x),_),mem_product.mpr ⟨hx,ha⟩,?_⟩
  change (x+t)/q^i*q^i-x=t
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  ring

def edge (f : ℂ → ℂ) (A : Finset ℂ) := (A.image f \ A).card

theorem translation (hq : q ≠ 0) (t : ℂ) (n H : ℕ) :
    H * edge (·+1) (block q (digits H q n) n t) ≤ n * (digits H q n).card := by
  let Y := digits H q n
  let B := block q Y n t
  let U (j : ℕ) := (Y.image (· + q^j) \ Y).image fun y => (y+t)/q^j
  have hs : B.image (· + 1) \ B ⊆ (range n).biUnion U := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_block.mp hz
    have he : (y+q^j+t)/q^j = (y+t)/q^j+1 := by
      rw [add_right_comm,add_div,div_self (pow_ne_zero _ hq)]
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨_,mem_sdiff.mpr
      ⟨mem_image_of_mem _ hy,fun h => hm (mem_block.mpr ⟨j,hj,_,h,he⟩)⟩,he⟩⟩
  have hv (j : ℕ) (hj : j ∈ range n) : H * (U j).card ≤ Y.card :=
    (Nat.mul_le_mul_left _ card_image_le).trans (fibre_card q _ (mem_range.mp hj))
  calc
    _ ≤ H * ∑ j∈range n, (U j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ j∈range n, H * (U j).card := by rw [mul_sum]
    _ ≤ ∑ _j∈range n, Y.card := sum_le_sum hv
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem dilation (hq : q ≠ 0) (t : ℂ) (Y : Finset ℂ) (n : ℕ) :
    n * edge (q*·) (block q Y n t) ≤ (block q Y n t).card :=
  dilate_card hq _ _

theorem edge_union (f : ℂ → ℂ) (A B : Finset ℂ) :
    edge f (A ∪ B) ≤ edge f A + edge f B := by
  have hs : (A ∪ B).image f \ (A ∪ B) ⊆ (A.image f \ A) ∪ (B.image f \ B) := by
    rw [image_union]
    intro z hz
    obtain ⟨h,hz⟩ := mem_sdiff.mp hz
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun h' => hz (mem_union_left _ h')⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun h' => hz (mem_union_right _ h')⟩)
  exact (card_le_card hs).trans (card_union_le ..)

theorem many (hq : 1 < ‖q‖) (n H r : ℕ) :
    ∃ B : Finset ℂ, B.card = r * (n * (digits H q n).card) ∧
      H * edge (·+1) B ≤ B.card ∧ n * edge (q*·) B ≤ B.card := by
  have hne : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  induction r with
  | zero => exact ⟨∅,by simp [edge]⟩
  | succ r ih =>
    obtain ⟨B,hb,ht,hd⟩ := ih
    obtain ⟨t,he,hs⟩ := separate hq (digits H q n) B n
    refine ⟨B ∪ block q (digits H q n) n t,?_,?_,?_⟩
    · exact (card_union_of_disjoint hs).trans (by rw [hb,he,Nat.succ_mul])
    · rw [card_union_of_disjoint hs]
      apply le_trans (Nat.mul_le_mul_left H (edge_union _ _ _))
      rw [Nat.mul_add,he]
      exact Nat.add_le_add ht (translation hne t n H)
    rw [card_union_of_disjoint hs]
    apply le_trans (Nat.mul_le_mul_left n (edge_union _ _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add hd (dilation hne t _ _)

end Directions.Critical.ComplexGap.Fill
