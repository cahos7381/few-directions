/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperBox
public import Profile31.Overlaps.CGTailReps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Shifted layers of unequal sizes. Dilating a layer covers the entire
translated boundary of the preceding layer apart from the last one. -/

open Tail

variable {q t : ℂ} {s n j : ℕ} {A B : Finset ℂ} {Y : ℕ → Finset ℂ}

def layer (q t : ℂ) (j : ℕ) (X : Finset ℂ) :=
  X.image fun x => (x+t)/q^j

theorem layer_card (hq : q≠0) (t : ℂ) (j : ℕ) (X : Finset ℂ) :
    (layer q t j X).card=X.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel
    ((div_left_inj₀ (pow_ne_zero _ hq)).mp h))

def stack (q t : ℂ) (n : ℕ) (Y : ℕ → Finset ℂ) :=
  (range n).biUnion fun j => layer q t j (Y j)

theorem stack_bound (q t : ℂ) (n : ℕ) (Y : ℕ → Finset ℂ) :
    (stack q t n Y).card ≤ ∑ j∈range n, (Y j).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem separate (hq : q≠0) (hi : Set.InjOn (fun i : ℕ => q^i) ↑(range n))
    (Y : ℕ → Finset ℂ) (A : Finset ℂ) :
    ∃ t : ℂ, (stack q t n Y).card = ∑ j∈range n, (Y j).card ∧
      Disjoint A (stack q t n Y) := by
  let S := (range n).sigma fun j => Y j
  let collide (p : (Σ _ : ℕ, ℂ) × (Σ _ : ℕ, ℂ)) :=
    (p.2.2*q^p.1.1-p.1.2*q^p.2.1)/(q^p.2.1-q^p.1.1)
  let hit (p : (Σ _ : ℕ, ℂ) × ℂ) := p.2*q^p.1.1-p.1.2
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image collide ∪ (S ×ˢ A).image hit)
  have hd : (range n : Set ℕ).PairwiseDisjoint (fun j => layer q t j (Y j)) := by
    intro i hi' j hj hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    have hp : q^j ≠ q^i := fun h => hij (hi hi' hj h.symm)
    apply ht
    apply mem_union_left
    refine mem_image.mpr ⟨(⟨i,x⟩,⟨j,y⟩),mem_product.mpr
      ⟨mem_sigma.mpr ⟨hi',hx⟩,mem_sigma.mpr ⟨hj,hy⟩⟩,?_⟩
    change (y*q^i-x*q^j)/(q^j-q^i) = t
    rw [div_eq_iff (sub_ne_zero.mpr hp)]
    linear_combination (div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)).mp he
  refine ⟨t,?_,disjoint_left.mpr ?_⟩
  · rw [stack,card_biUnion hd]
    exact sum_congr rfl fun _ _ => layer_card hq ..
  intro a ha hm
  obtain ⟨i,hi',hm⟩ := mem_biUnion.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  apply ht
  apply mem_union_right
  refine mem_image.mpr ⟨(⟨i,x⟩,_),mem_product.mpr ⟨mem_sigma.mpr ⟨hi',hx⟩,ha⟩,?_⟩
  change (x+t)/q^i*q^i-x=t
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hq)]
  ring

theorem joint_disjoint (A : Finset ℂ) (q : ℂ) : Disjoint A (joint A q) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  rcases mem_union.mp hy with hy|hy <;> exact (mem_sdiff.mp hy).2 hx

theorem envelope (hq : q≠0) (t : ℂ)
    (hy : ∀ j<n, Y (j+1)=Y j ∪ (Y j).image (·+q^j)) :
    let X := stack q t n Y
    X ∪ joint X q ⊆ (Y 0).image (fun x => q*(x+t)) ∪ stack q t n (fun j => Y (j+1)) := by
  intro X z hz
  rcases mem_union.mp hz with hx|hx
  · obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hx
    obtain ⟨x,hm,rfl⟩ := mem_image.mp hz
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ?_⟩
    dsimp only
    rw [hy _ (mem_range.mp hj)]
    exact mem_union_left _ hm
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨y,hy',rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy'
    obtain ⟨x,hm,rfl⟩ := mem_image.mp hy'
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨x+q^j,?_,?_⟩⟩
    · dsimp only
      rw [hy _ (mem_range.mp hj)]
      exact mem_union_right _ (mem_image_of_mem _ hm)
    rw [add_right_comm,add_div,div_self (pow_ne_zero _ hq)]
  obtain ⟨y,hy',rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
  obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy'
  obtain ⟨x,hm,rfl⟩ := mem_image.mp hy'
  rw [mem_range] at hj
  cases j with
  | zero => exact mem_union_left _ (mem_image.mpr ⟨x,hm,by simp⟩)
  | succ j =>
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨x,hm,?_⟩⟩
    rw [pow_succ',←mul_div_assoc,mul_div_mul_left _ _ hq]

theorem outside (hq : q≠0) (hy : ∀ j<n, Y (j+1)=Y j ∪ (Y j).image (·+q^j))
    (hc : (stack q t n Y).card = ∑ j∈range n, (Y j).card) :
    (joint (stack q t n Y) q).card ≤ (Y n).card := by
  have hb := (card_le_card (envelope hq t hy)).trans (card_union_le ..)
  rw [card_union_of_disjoint (joint_disjoint ..),hc] at hb
  have hu := hb.trans (Nat.add_le_add card_image_le (stack_bound ..))
  have he : (∑ j∈range n, (Y j).card)+(Y n).card =
      (∑ j∈range n, (Y (j+1)).card)+(Y 0).card := by
    rw [←sum_range_succ,sum_range_succ']
  omega

theorem joint_union (A B : Finset ℂ) (q : ℂ) :
    (joint (A ∪ B) q).card ≤ (joint A q).card + (joint B q).card := by
  have aux (f : ℂ → ℂ) :
      (A ∪ B).image f \ (A ∪ B) ⊆ (A.image f \ A) ∪ (B.image f \ B) := by
    rw [image_union]
    intro z hz
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hz
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,fun h => hy (mem_union_left _ h)⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun h => hy (mem_union_right _ h)⟩)
  have hs : joint (A ∪ B) q ⊆ joint A q ∪ joint B q := by
    apply (union_subset_union (aux (·+1)) (aux (q*·))).trans
    unfold joint Fibres.ends
    apply subset_of_eq
    ac_rfl
  exact (card_le_card hs).trans (card_union_le ..)

theorem many (hq : q≠0) (hs : 1≤s)
    (hi : Set.InjOn (fun i : ℕ => q^i) ↑(range n)) (r : ℕ) :
    ∃ A : Finset ℂ, A.card=r*mass q s n ∧
      s*n*(joint A q).card ≤ (s+1)*A.card := by
  induction r with
  | zero => exact ⟨∅,by simp [joint,Fibres.ends]⟩
  | succ r ih =>
    obtain ⟨A,ha,h⟩ := ih
    let Y (j : ℕ) := box q s j n
    obtain ⟨t,hc,hd⟩ := separate hq hi Y A
    let B := stack q t n Y
    have hb : B.card=mass q s n := hc
    have he : s*n*(joint B q).card ≤ (s+1)*B.card := by
      rw [hb]
      exact (Nat.mul_le_mul_left _ (outside hq (fun _ hj => grow q hs hj) hc)).trans
        (telescope q hs (le_refl n))
    refine ⟨A ∪ B,?_,?_⟩
    · rw [card_union_of_disjoint hd,ha,hb,Nat.succ_mul]
    apply (Nat.mul_le_mul_left _ (joint_union ..)).trans
    rw [card_union_of_disjoint hd,mul_add,mul_add]
    exact Nat.add_le_add h he

end Directions.Critical.ComplexGap.Taper
