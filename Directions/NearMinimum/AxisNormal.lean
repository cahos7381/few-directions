module

public import Directions.NearMinimum.AxialHole

/-!
# A saturated polygon with an odd number of interior points

Below the right-angle threshold there is at most one missing root.
In the latter case the missing vertex must be on the far side.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Twin Apex Chord

variable {h n k r : ℕ} {A P Q : Finset ℂ} {p x y : ℂ}

theorem rotated_cut (a : Short h r) (hx : x ∈ roots h) (hx0 : x ≠ 0)
    (hy : y ∈ roots h) (hy' : y^2 = x*(x*edge h^r))
    (he : Even h) (hp : p = x*pole h r) :
    Gap h r (x⁻¹*y) ∧
    (insert p ((roots h).erase y)).image (multiplyBy x⁻¹ (inv_ne_zero hx0)) =
      cut h r (x⁻¹*y) := by
  have hi := inv_mem_roots a.pos hx
  refine ⟨⟨a,he,mul_mem_roots a.pos hi hy,?_⟩,?_⟩
  · rw [mul_pow,hy',pow_two,mul_assoc,inv_mul_cancel_left₀ hx0,inv_mul_cancel_left₀ hx0]
  rw [cut,image_insert,image_erase (multiplyBy _ (inv_ne_zero hx0)).injective,
    root_rotation_image a.pos hi (inv_ne_zero hx0),multiplyBy_apply,multiplyBy_apply,hp,inv_mul_cancel_left₀ hx0]

theorem normal_gap (hS : Saturated A p h) (hg : General (insert p A))
    (hc : (insert p A).card = n) (hk : (innerPoints (insert p A)).card = k)
    (ho : Odd k) (he : Even h) (hy : y ∈ roots h) (ha : A = (roots h).erase y)
    (hr : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → Touch p t → Touch p u → t^2+u^2 ≠ 0) :
    affineClass (insert p A) = affineClass (far n k) := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := hS.contacts
  obtain ⟨r,a,x,hx,h₁,h₂⟩ := ordered_contacts hS.pos (hS.sub ht) (hS.sub hu) hn ht' hu'
  have hx0 := unit_ne (roots_unit hS.pos hx)
  have hyp : y ∉ A := by rw [ha];simp
  have hy' := (hS.only_axis ht hu hn ht' hu' (hr t ht u hu hn ht' hu') hy hyp).2
  have hp0 := norm_pos_iff.mp (zero_lt_one.trans (ht'.outside (roots_unit hS.pos (hS.sub ht)) hS.off))
  have hne : x ≠ x*edge h^r := fun e => a.different (mul_left_cancel₀ hx0 ((mul_one x).trans e))
  have heq : y^2 = x*(x*edge h^r) := by
    rw [hy',←ht'.code_eq hu' hn hp0,h₁.code_eq h₂ hne hp0]
  let F := multiplyBy x⁻¹ (inv_ne_zero hx0)
  obtain ⟨b,he⟩ := rotated_cut a hx hx0 hy heq he (pole_identified a hx0 h₁ h₂)
  have h : (insert p A).image F = cut h r (x⁻¹*y) := by rw [ha];exact he
  have hG := hg.image_affine F
  rw [h] at hG
  have hv := b.unique_odd hG (by rw [←h,card_image_of_injective _ F.injective,hc])
    (by rw [←h,card_inner_image,hk]) ho
  exact affineClass_eq_iff.mpr ⟨F,h.trans hv⟩

theorem two_models (hS : Saturated A p h) (hg : General (insert p A))
    (hc : (insert p A).card = n) (hk : (innerPoints (insert p A)).card = k)
    (ho : Odd k) (hs : 4*k+37 < n) :
    affineClass (insert p A) = affineClass (plain n k) ∨
      affineClass (insert p A) = affineClass (far n k) := by
  have hnon : p ∉ A := fun h => hS.off (roots_unit hS.pos (hS.sub h))
  have hle := card_le_card hS.sub
  rw [card_roots hS.pos] at hle
  have hcard := card_insert_of_notMem hnon
  have hsize : 2 < h := by omega
  by_cases he : A = roots h
  · left
    have hv := hS.contacts
    rw [he] at hg hk hc hv ⊢
    exact Valid.canonical (h := h) (p := p) ⟨hsize,hS.off,hg,hv⟩ hc hk
  have hsub : A ⊆ insert p A := subset_insert ..
  have hem : (A \ insert p A).card ≤ 1 := by rw [sdiff_eq_empty_iff_subset.mpr hsub,card_empty];omega
  have hr (t) (ht : t ∈ A) (u) (hu : u ∈ A) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
      t^2+u^2 ≠ 0 := hS.not_quarter (mem_insert_self ..) hg (by omega)
        (Or.inl hsub) hem (by omega) ht hu hn ht' hu'
  obtain ⟨y,hy,hne⟩ := not_subset.mp (fun h => he (Subset.antisymm hS.sub h))
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := hS.contacts
  have h1 := hr t ht u hu hn ht' hu'
  have h2 := hS.one_hole ht hu hn ht' hu' h1
  have h3 := hS.sub (hS.only_axis ht hu hn ht' hu' h1 hy hne).1
  have he' : Even h := by
    by_contra h
    rw [mem_roots hS.pos,(Nat.not_even_iff_odd.mp h).neg_pow,(mem_roots hS.pos).mp hy] at h3
    norm_num at h3
  have ha : A = (roots h).erase y := by
    ext z
    refine ⟨fun hz => mem_erase.mpr ⟨fun e => hne (e ▸ hz),hS.sub hz⟩,?_⟩
    intro hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    exact by_contra (fun h => hzy (card_le_one.mp h2 _ (mem_sdiff.mpr ⟨hz,h⟩)
      _ (mem_sdiff.mpr ⟨hy,hne⟩)))
  exact Or.inr (normal_gap hS hg hc hk ho he' hy ha hr)

end Solo

end Directions
