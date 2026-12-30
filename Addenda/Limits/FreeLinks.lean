module

public import Addenda.Limits.FreeLabels

/-!
# Vanishing after arbitrary weights constant on each frequency class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def sound (Y : Finset ℂ) (τ : ℂ → ℂ) := ∀ y ∈ Y, τ y ≠ 0

theorem sound_id (hh : 0 < h) (hy : Y ⊆ roots h) : sound Y id :=
  fun _ hm => unit_ne (roots_unit hh (hy hm))

namespace Tile

variable (g : Ref h conductor p Y (productOf Y)) (b : Tile h p X r W)

include b in
theorem size : X.card ≤ 4 := by
  have ht : ∑ _ ∈ X, 1 ≤ ∑ x ∈ X, W x := sum_le_sum fun x hx => b.nz _ hx
  simpa using ht.trans b.weight

include b g

theorem vanish :
    ∑ i ∈ marks X ×ˢ Y, (coef W i:ℂ)*freq r (productOf Y) i = 0 := by
  rw [expand_sum g,b.full,zero_mul]

theorem split {T : Finset (Mark × ℂ)} (ht : T ⊆ marks X ×ˢ Y)
    (hu : ∑ i ∈ T, (coef W i:ℂ)*freq r (productOf Y) i ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ (marks X ×ˢ Y) \ T,
      (freq r (productOf Y) j)^conductor = (freq r (productOf Y) i)^conductor := by
  have hc : (marks X ×ˢ Y).card ≤ 8*Y.card := by
    rw [card_product,mark_size];exact Nat.mul_le_mul_right _ (by have := b.size;omega)
  have hs : covers conductor (marks X ×ˢ Y).card :=
    fun k hk ht => g.cover _ hk (ht.trans hc)
  have hv : ∀ i ∈ marks X ×ˢ Y, freq r (productOf Y) i ∈ roots h := by
    rintro ⟨i,y⟩ hi
    obtain ⟨hi,hy⟩ := mem_product.mp hi
    exact mul_mem_roots g.pos (mon_mem g.pos b.sub b.base hi)
      (factor_mem g.pos g.sub g.base (mem_marks.mpr hy))
  obtain ⟨i,hi,j,hj,he⟩ := link g.pos hs hv (vanish g b) ht hu
  rw [div_pow,div_eq_iff (pow_ne_zero _ (unit_ne (roots_unit g.pos (hv _ (ht hi))))),one_mul] at he
  exact ⟨i,hi,j,hj,he⟩

theorem twist_zero (F : Mark × ℂ → ℂ)
    (hf : ∀ i ∈ marks X ×ˢ Y, ∀ j ∈ marks X ×ˢ Y,
      freq r (productOf Y) j ^ conductor = freq r (productOf Y) i ^ conductor → F j = F i) :
    ∑ i ∈ marks X ×ˢ Y, (coef W i:ℂ)*freq r (productOf Y) i * F i = 0 := by
  let S := marks X ×ˢ Y
  rw [←sum_fiberwise_of_maps_to (t := S.image F) (g := F) (fun i hi => mem_image_of_mem F hi)]
  apply sum_eq_zero
  intro z _
  have hs (i) (hi : i ∈ S.filter fun i => F i = z) :
      (coef W i:ℂ)*freq r (productOf Y) i * F i =
      (coef W i:ℂ)*freq r (productOf Y) i * z := by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl hs,←sum_mul]
  suffices (∑ i ∈ S.filter (fun i => F i = z), (coef W i:ℂ)*freq r (productOf Y) i) = 0 by
    rw [this,zero_mul]
  by_contra he
  obtain ⟨i,hi,j,hj,ht⟩ := Tile.split g b (filter_subset ..) he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact hj' (mem_filter.mpr ⟨hj,(hf i hi j hj ht).trans hi'⟩)

end Tile


variable (g : Ref h conductor p Y (productOf Y)) (b : Tile h p X r W)

include g b

theorem link_marks (hs : S ⊆ marks X) (hp : 0 < S.card) (ht : S.card < (marks X).card) :
    ∃ i ∈ S, ∃ j ∈ marks X \ S, ∃ x ∈ Y, ∃ y ∈ Y,
      freq r (productOf Y) (j,y)^conductor = freq r (productOf Y) (i,x)^conductor := by
  have ne : ∑ i ∈ S ×ˢ Y, (coef W i:ℂ)*freq r (productOf Y) i ≠ 0 := by
    rw [expand_sum g]
    exact mul_ne_zero (b.proper S hs hp ht) (neg_ne_zero.mpr g.ne)
  obtain ⟨⟨i,x⟩,hi,⟨j,y⟩,hj,he⟩ := Tile.split g b (product_subset_product hs (Subset.refl _)) ne
  obtain ⟨hi,hx⟩ := mem_product.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hj,hy⟩ := mem_product.mp hj
  exact ⟨_,hi,_,mem_sdiff.mpr ⟨hj,fun h => hj' (mem_product.mpr ⟨h,hy⟩)⟩,_,hx,_,hy,he⟩

end Generic

end Trace

end Directions
