module

public import Lift30.Background.Orders.SharedStructure

/-!
# A triangular error term on the side with few common points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

variable {T S : Finset ℂ} {r : ℝ} {t k : ℕ}

variable {J R W : Finset ℂ} {a g : ℕ}

def sums (T : Finset ℂ) := (T ×ˢ T).image (fun z => code (z.1+z.2))

theorem sum_mem (hp : p ∈ T) (hq : q ∈ T) : code (p+q) ∈ sums T :=
  mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

theorem sum_count (T : Finset ℂ) : 2*(sums T).card ≤ T.card*(T.card+1) := by
  induction T using Finset.induction_on with
  | empty => simp [sums]
  | @insert p T hp ih =>
    let F := fun x => code (p+x)
    have hs : sums (insert p T) ⊆ sums T ∪ (insert p T).image F := by
      intro d hd
      obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp hd
      obtain ⟨hx,hy⟩ := mem_product.mp hw
      change x ∈ insert p T at hx
      change y ∈ insert p T at hy
      rcases mem_insert.mp hx with h|hx'
      · subst x
        exact mem_union_right _ (mem_image_of_mem F hy)
      rcases mem_insert.mp hy with h|hy'
      · subst y
        dsimp only
        rw [add_comm]
        exact mem_union_right _ (mem_image_of_mem F (mem_insert_of_mem hx'))
      exact mem_union_left _ (sum_mem hx' hy')
    have hc := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem hp] at hc ⊢
    linarith only [ih,hc]

theorem axis_sum (hp : p ∈ T) : code p ∈ sums T := by
  by_cases hz : p = 0
  · simpa [hz] using sum_mem hp hp
  have ht := opposite_axis hz
  rw [fan,fan,sub_neg_eq_add,zero_sub,code_neg] at ht
  rw [←ht]
  exact sum_mem hp hp

theorem Near.odd_upper (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    (crossCodes P Q).card ≤ h+(A ∪ negs B).card*(D-1)+(D-1)*D/2 := by
  let S := A ∪ negs B
  let T := folded P Q A B
  have hs : S ⊆ roots h := union_subset l.roots l.negative
  have ht : T.card = D-1 := a.fold_card l hh
  let L := (S ×ˢ T).image (fun z => code (z.1+z.2))
  have hd (x) (hx : x ∈ S) : code x ∈ roots h := by
    rw [code_unit (roots_unit l.pos (hs hx)),pow_two]
    exact mul_mem_roots l.pos (hs hx) (hs hx)
  have hm (x) (hx : x ∈ S) (y) (hy : y ∈ T) : code (x+y) ∈ L :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have hu : crossCodes P Q ⊆ roots h ∪ L ∪ sums T := by
    intro d hd'
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_cross.mp hd'
    by_cases h₀ : x = 0
    · subst x
      rw [zero_sub]
      by_cases h₁ : y ∈ B
      · exact mem_union_left _ (mem_union_left _ (hd _ (mem_union_right _ (mem_image_of_mem _ h₁))))
      exact mem_union_right _ (axis_sum (mem_union_right _ (mem_image_of_mem _
        (mem_erase.mpr ⟨hn.symm,mem_sdiff.mpr ⟨hy,h₁⟩⟩))))
    by_cases h₁ : y = 0
    · rw [h₁,sub_zero]
      by_cases h₂ : x ∈ A
      · exact mem_union_left _ (mem_union_left _ (hd _ (mem_union_left _ h₂)))
      exact mem_union_right _ (axis_sum (mem_union_left _ (mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨hx,h₂⟩⟩)))
    have hx' : x ∈ S ∨ x ∈ T := by
      by_cases ha : x ∈ A
      · exact .inl (mem_union_left _ ha)
      exact .inr (mem_union_left _ (mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨hx,ha⟩⟩))
    have hy' : -y ∈ S ∨ -y ∈ T := by
      by_cases hb : y ∈ B
      · exact .inl (mem_union_right _ (mem_image_of_mem _ hb))
      exact .inr (mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨h₁,mem_sdiff.mpr ⟨hy,hb⟩⟩)))
    rw [sub_eq_add_neg]
    rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
    · rw [code_sum l.pos hh (hs hx') (hs hy')]
      exact mem_union_left _ (mem_union_left _ (mul_mem_roots l.pos (hs hx') (hs hy')))
    · exact mem_union_left _ (mem_union_right _ (hm _ hx' _ hy'))
    · rw [add_comm]
      exact mem_union_left _ (mem_union_right _ (hm _ hy' _ hx'))
    exact mem_union_right _ (sum_mem hx' hy')
  have h₁ : L.card ≤ S.card*(D-1) := card_image_le.trans (by rw [card_product,ht])
  have h₂ := sum_count T
  rw [ht,show D-1+1=D by have := a.two;omega] at h₂
  have h₃ := card_union_le (roots h) L
  rw [card_roots l.pos] at h₃
  have h₄ := (card_le_card hu).trans (card_union_le ..)
  change _ ≤ h+S.card*(D-1)+_
  omega



theorem Near.odd_total (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (hz : 0 ∈ P ∪ Q) :
    n+unmatched P Q = (A ∪ negs B).card + D := by
  have hs := a.cover_fold l hh
  have hu : 0 ∈ P ∪ negs Q := by
    rwa [mem_union,mem_negs,neg_zero,←mem_union]
  have ht : (A ∪ negs B) ∪ folded P Q A B ⊆ P ∪ negs Q := by
    refine union_subset (union_subset_union a.left (image_mono _ a.swap.left)) ?_
    have h₁ : side P A ⊆ P := (erase_subset ..).trans sdiff_subset
    have h₂ : side Q B ⊆ Q := (erase_subset ..).trans sdiff_subset
    exact union_subset_union h₁ (image_mono _ h₂)
  have hx : A ∪ negs B ⊆ roots h := union_subset l.roots l.negative
  have hd : Disjoint (A ∪ negs B) (folded P Q A B) := disjoint_left.mpr fun _ hm hn =>
    (a.fold_info hn).2 (roots_unit l.pos (hx hm))
  have hn : 0 ∉ (A ∪ negs B) ∪ folded P Q A B := fun h =>
    (mem_union.mp h).elim (fun hm => unit_ne (roots_unit l.pos (hx hm)) rfl)
      (fun hm => (a.fold_info hm).1 rfl)
  have hc := card_le_card (insert_subset hu ht)
  rw [card_insert_of_notMem hn,card_union_of_disjoint hd,a.fold_card l hh] at hc
  have := a.size
  have := a.two
  unfold unmatched at *
  omega

theorem Near.odd_sandwich (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    let k := D-1
    let s := (A ∪ negs B).card
    s + D = n+unmatched P Q ∧
    h+s*k+10*k ≤ (crossCodes P Q).card + 28*k^2 ∧
      (crossCodes P Q).card ≤ h+s*k+k*D/2 := by
  obtain ⟨hz,_,_⟩ := a.full l he
  have hs := a.odd_total l hh hz
  have h₁ := a.fold_pairs l hh
  rw [ite_eq_left hz] at h₁
  have h₂ := card_sdiff_add_card_eq_card a.main.sub
  have := a.main.bound
  have := a.two
  have ht : (doublets P Q A B).card = D-1 := by omega
  have hm := a.mirror_budget l hh
  rw [ht] at hm
  refine ⟨hs.symm,?_,a.odd_upper l hh⟩
  have hf := Nat.sub_add_cancel a.limit
  have hd : D-1+1 = D := by omega
  linarith only [hm,hf,congrArg (· * (D-1)) hs,congrArg (· * n) hd,congrArg ((D-1) * ·) hd]

end Duo

end Directions
