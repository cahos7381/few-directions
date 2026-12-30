module

public import Lift30.Background.Structure.PolarBuild

/-!
# Fixing the first tangency at the vertex 1
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo

variable {p t x y c : ℂ} {h : ℕ}

theorem model_turn (hh : 0 < h) (hc : c ∈ roots h) (hn : c ≠ 0) (p x y : ℂ) :
    (model h p x y).image (multiplyBy c hn) = model h (c*p) (c*x) (c*y) := by
  have ge : (roots h).image (multiplyBy c hn) = roots h := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ hx => mul_mem_roots hh hc hx)
    rw [card_image_of_injective _ (multiplyBy c hn).injective]
  rw [model,Trim.figure,image_insert,image_insert,cut,
    image_sdiff _ _ (multiplyBy c hn).injective,ge,image_insert,image_singleton]
  simp only [multiplyBy_apply,mul_neg]
  rfl

theorem Frame.turn (a : Frame h p x y) (hc : c ∈ roots h) : Frame h (c*p) (c*x) (c*y) := by
  have hu := roots_unit a.pos hc
  have hn := unit_ne hu
  have hi := mul_right_injective₀ hn
  have hm {z} (hz : z ∈ roots h) := mul_mem_roots a.pos hc hz
  have ho : 1 < ‖c*p‖ := by rw [norm_mul,hu,one_mul];exact a.outside
  refine ⟨⟨a.pos,ho⟩,a.large,a.even,hm a.left,hm a.right,hi.ne a.diff,
    by rw [←mul_neg];exact hi.ne a.separate,?_⟩
  rcases a.kind with b|b
  · obtain ⟨t,ht,u,hu',hne,ht',hu''⟩ := b.contacts
    refine Or.inl ⟨b.size,b.even,ho.ne',?_,_,hm ht,_,hm hu',hi.ne hne,rotate_through hu ht',
      rotate_through hu hu''⟩
    rw [←Twin.rotate_config a.pos hc hn]
    exact b.general.image_affine _
  obtain ⟨t,ht,ht'⟩ := b.tangent
  have hd := inv_mem_roots a.pos hc
  refine Or.inr ⟨?_,⟨_,hm ht,rotate_through hu ht'⟩,rotate_through hu b.secant,?_⟩
  · intro he
    rw [code_mul,code_unit hu,sq] at he
    apply b.axis
    have := mul_mem_roots a.pos hd (mul_mem_roots a.pos hd he)
    rwa [mul_assoc c c,inv_mul_cancel_left₀ hn,inv_mul_cancel_left₀ hn] at this
  intro u hu' v hv hc' hne
  have hf := rotate_through (roots_unit a.pos hd) hc'
  rw [inv_mul_cancel_left₀ hn] at hf
  have hi' := mul_right_injective₀ (inv_ne_zero hn)
  have heq := b.only _ (mul_mem_roots a.pos hd hu') _ (mul_mem_roots a.pos hd hv)
    hf (hi'.ne hne)
  simpa only [inv_mul_eq_iff_eq_mul₀ hn] using heq

/-- Intersection of the tangent at 1 and the line through x,y. -/
def joint (x y : ℂ) := (x+y-2*x*y)/(1-x*y)

theorem joint_eq (ht : Touch p 1) (hc : Through p x y) (hp : ‖p‖ ≠ 1)
    (hn : x ≠ y) : joint x y = p := by
  have hx : x ≠ 1 := by rintro rfl;exact hn (through_unique hp norm_one ht hc)
  have hy : y ≠ 1 := by rintro rfl;exact hn (through_unique hp norm_one hc.swap ht)
  rw [joint,div_eq_iff (sub_ne_zero.mpr (Cot.through_product ht hc hx hy).symm)]
  unfold Through at hc
  unfold Touch at ht
  linear_combination x*y*ht-hc

def raw (n : ℕ) : Finset (ℂ × ℂ × ℂ) :=
  ((range n ×ˢ (roots n ×ˢ roots n)).image fun d => (Twin.pole n d.1,d.2)) ∪
    ((roots n ×ˢ roots n).image fun d => (joint d.1 d.2,d))

theorem raw_size (hh : 0 < h) : (raw h).card ≤ h^3+h^2 := by
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product,card_product,card_range,card_roots hh]
  exact le_of_eq (by ring)

theorem Frame.normalize (a : Frame h p x y) :
    ∃ c ∈ roots h, (c*p,c*x,c*y) ∈ raw h := by
  rcases a.kind with b|b
  · obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := b.contacts
    obtain ⟨r,c,w⟩ := Hidden.angle a.pos ht hu hn ht' hu'
    have h := w.short.stop
    refine ⟨_,w.root,mem_union_left _ (mem_image.mpr
      ⟨(r,c*x,c*y),mem_product.mpr ⟨mem_range.mpr (by omega),mem_product.mpr
      ⟨mul_mem_roots a.pos w.root a.left,mul_mem_roots a.pos w.root a.right⟩⟩,?_⟩)⟩
    exact Prod.ext w.eq.symm rfl
  obtain ⟨t,ht,ht'⟩ := b.tangent
  have hi := inv_mem_roots a.pos ht
  have hv := roots_unit a.pos hi
  have hj := rotate_through hv ht'
  rw [inv_mul_cancel₀ (unit_ne (roots_unit a.pos ht))] at hj
  refine ⟨_,hi,mem_union_right _ (mem_image.mpr ⟨(t⁻¹*x,t⁻¹*y),mem_product.mpr
    ⟨mul_mem_roots a.pos hi a.left,mul_mem_roots a.pos hi a.right⟩,?_⟩)⟩
  exact Prod.ext (joint_eq hj (rotate_through hv b.secant) (a.turn hi).off (a.turn hi).diff) rfl

end Polar

end Directions
