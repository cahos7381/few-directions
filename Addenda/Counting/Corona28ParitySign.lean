module

public import Addenda.Counting.Corona28ParityRoots

/-!
# The two candidate stacks differ only by a genuine support symmetry

In the exact inverse theorem a 2h-th root z appears. It can always be
replaced, up to the same h-coset, by a rotation w whose square preserves
the product. In particular a rigid endpoint and even h force z^h = 1.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Signed TwoAtom Turn.Petals

variable {P Q D E S T : Finset ℂ} {h t k : ℕ} {a b g z x y : ℂ}

theorem half_sign (hh : 0<h) (hz : z∈roots (2*h)) : z^h=1 ∨ z^h= -1 := by
  have he := (mem_roots (Nat.mul_pos (by decide : 0<2) hh)).mp hz
  rw [mul_comm 2 h,pow_mul] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he,one_pow])

theorem repair (hh : 0<h) (ha : a≠0) (hz : z∈roots (2*h))
    (hs : E⊆layer h a) (ht : T⊆layer h (z*a)) (he : E*E=T*T)
    (hm : (E*E).card<2*E.card) (hn : (T*T).card<2*T.card) :
    ∃ w∈roots (2*h), w^h=z^h ∧ ∀ y∈E*E, w^2*y∈E*E := by
  have hp : 0<2*h := by omega
  rcases half_sign hh hz with he'|he'
  · exact ⟨1,one_mem_roots hp,by rw [one_pow,he'],fun y hy => by simpa⟩
  rcases Nat.even_or_odd h with ho|ho
  · obtain ⟨k,hk⟩ := ho
    rw [←two_mul] at hk
    subst h
    have hz' := unit_ne (roots_unit hp hz)
    have hx : a^(2*k)≠(z*a)^(2*k) := by
      rw [mul_pow,he',neg_one_mul]
      intro hi
      exact pow_ne_zero (2*k) ha (by linear_combination (norm:=ring) (hi / 2))
    obtain ⟨x,hx,hx',hf⟩ := both_signs (by omega) ha (mul_ne_zero hz' ha) hs ht he hm hn hx
    obtain ⟨w,rfl⟩ := root_exists (by decide : 0<2) (unit_ne (roots_unit hh hx))
    refine ⟨w,?_,?_,hf⟩
    · rw [mem_roots hp,pow_mul]
      exact (mem_roots hh).mp hx
    rw [pow_mul,he']
    exact hx'
  refine ⟨-1,?_,?_,fun y hy => by simpa⟩
  · rw [mem_roots hp,pow_mul]
    simp
  rw [ho.neg_one_pow,he']

namespace Cut

variable (c : Cut P a g h t)
include c

theorem sign_correction (hz : z∈roots (2*h)) (d : Cut Q (z*a) g h t)
    (he : tip Q (z*a) h * tip Q (z*a) h=tip P a h * tip P a h) :
    ∃ w∈roots (2*h), w^h=z^h ∧ (P*P).image (w^2*·)=P*P := by
  obtain ⟨w,hw,hp,ht⟩ := repair c.frame.pos (unit_ne c.frame.anchor) hz
    (show tip P a h ⊆ layer h a from inter_subset_right)
    (show tip Q (z*a) h ⊆ layer h (z*a) from inter_subset_right) he.symm
    (by have := c.budget;omega) (by have := d.budget;omega)
  have hw' := unit_ne (roots_unit (Nat.mul_pos (by decide : 0<2) c.frame.pos) hw)
  have hi := mul_right_injective₀ (pow_ne_zero 2 hw')
  have hE : (tip P a h * tip P a h).image (w^2*·)=tip P a h * tip P a h :=
    eq_of_subset_of_card_le (image_subset_iff.mpr ht) (card_image_of_injective _ hi).ge
  refine ⟨w,hw,hp,?_⟩
  obtain ⟨hs,hl⟩ := c.frame.rotate_square hw
  rw [c.products,image_union,image_sdiff _ _ hi,stack_rotate,rotate_layer,←mul_pow,hs,hl,hE]

theorem repair_inverse (hu : UnitSet Q) (hm : (Q*Q).card<2*Q.card) (he : P*P=Q*Q) :
    ∃ w∈roots (2*h), (P*P).image (w^2*·)=P*P ∧
      Q⊆(stack a g h t).image (w*·) := by
  obtain ⟨z,hz,d,ht⟩ := (c.inverse Q).mp ⟨hu,hm,he⟩
  obtain ⟨w,hw,hp,hs⟩ := c.sign_correction hz d ht
  refine ⟨w,hw,hs,?_⟩
  rw [stack_rotate,same_stack_start (c.frame.rotate hw) d.frame.anchor (by rw [mul_pow,mul_pow,hp])]
  exact d.sub

theorem fixed_stack (heven : Even h)
    (hr : ∀ u:ℂ, (∀ x∈P*P, u*x∈P*P) → u=1)
    (hu : UnitSet Q) (hm : (Q*Q).card<2*Q.card) (he : P*P=Q*Q) :
    Cut Q a g h t ∧ tip Q a h * tip Q a h = tip P a h * tip P a h := by
  obtain ⟨w,hw,hp,hs⟩ := c.repair_inverse hu hm he
  have hw' : w^2=1 := hr _ (image_subset_iff.mp hp.subset)
  have hh : w^h=1 := by
    obtain ⟨j,hj⟩ := heven
    rw [hj,←two_mul,pow_mul,hw',one_pow]
  rw [stack_rotate,same_stack_start (c.frame.rotate hw) c.frame.anchor
    (by rw [mul_pow,hh,one_mul])] at hs
  have ht : tip Q a h * tip Q a h = tip P a h * tip P a h := by
    rw [c.frame.tip_read hs,c.frame.tip_read c.sub,he]
  exact ⟨(c.frame.budget_iff hs).mpr (by rwa [ht,←c.product_count,he]),ht⟩

end Cut

end Directions.Corona
