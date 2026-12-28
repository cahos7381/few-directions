module

public import Directions.NearMinimum.RimInterior

/-!
# The remaining reflection

Reflection across the bisector between 1 and d preserves the missing
products as an unordered pair. It preserves the canonical subgroup
selection and reverses every external sign.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon Symmetry

variable {a k : ℕ} {d x y : ℂ} {f g : ℂ → Bool}

def mirror (d : ℂ) (f : ℂ → Bool) (x : ℂ) := f (d/x)

theorem Normal.mirror_normal (hf : Normal a d f) (ho : Odd a) : Normal a d (mirror d f) := by
  have h := step ho hf.top
  have hd := top_mem hf.top
  have hne (x y : ℂ) (hn : x ≠ y) : d/x ≠ d/y := fun e =>
    hn (inv_injective (mul_left_cancel₀ h.nz (by simpa only [div_eq_mul_inv] using e)))
  refine ⟨hf.top,by rw [mirror,div_one,hf.at_d h],
    ⟨hf.first.1,?_⟩,⟨hf.last.1,?_⟩⟩
  · intro x hx y hy hn hs
    exact hf.last.2 _ (quotient ho hd hx) _ (quotient ho hd hy) (hne _ _ hn)
      (by rw [div_mul_div_comm,hs,div_one,pow_two])
  intro x hx y hy hn hs
  exact hf.first.2 _ (quotient ho hd hx) _ (quotient ho hd hy) (hne _ _ hn)
    (by rw [div_mul_div_comm,hs,← pow_two,div_self (pow_ne_zero _ h.nz)])

theorem Normal.mirror_inside (hf : Normal a d f) (h : Step a d k) (hx : x ∈ roots k) :
    mirror d f x = f x :=
  ((hf.mirror_normal h.odd).local_eq h hx).trans (hf.local_eq h hx).symm

theorem Normal.mirror_outside (hf : Normal a d f) (h : Step a d k)
    (hx : x ∈ roots a) (hn : x^k ≠ 1) : mirror d f x ≠ f x := by
  have hi := inv_mem_roots h.odd.pos hx
  have hn' : (x⁻¹)^k ≠ 1 := by rw [inv_pow]; exact fun e => hn (inv_eq_one.mp e)
  have he : (x⁻¹)^k = (d/x)^k := by rw [inv_pow,div_pow,h.prim.pow_eq_one,one_div]
  rw [mirror,← hf.constant h hi (quotient h.odd (top_mem h.top) hx) hn' he]
  exact (hf.signs h).opposite _ hx hn |>.symm

theorem mirror_image (ho : Odd a) (hd : d ∈ upper a) (f : ℂ → Bool) :
    (shape a f).image (reflection d) = shape a (mirror d f) := by
  have hn := (step ho hd).nz
  rw [shape,shape,image_insert,reflection_apply hn,map_zero,mul_zero]
  congr 1
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨d/x,quotient ho (top_mem hd) hx,?_⟩
    have hi := inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos hx))
    rw [reflection_apply hn,pick,mirror,div_div_cancel₀ hn,pick]
    split <;> simp [div_eq_mul_inv,hi]
  rw [card_image_of_injective _ (reflection _).injective,boundary_card ho,boundary_card ho]

theorem mirror_class (ho : Odd a) (hd : d ∈ upper a) (f : ℂ → Bool) :
    affineClass (shape a (mirror d f)) = affineClass (shape a f) := by
  rw [← mirror_image ho hd,affineClass_image]

theorem Normal.fix_sign (hf : Normal a d f) (h : Step a d k) (hx : x ∈ roots a)
    (hn : x^k ≠ 1) :
    ∃ g, Normal a d g ∧ g x = true ∧ affineClass (shape a g) = affineClass (shape a f) := by
  by_cases he : f x = true
  · exact ⟨f,hf,he,rfl⟩
  have hv := hf.mirror_outside h hx hn
  refine ⟨mirror d f,hf.mirror_normal h.odd,?_,mirror_class h.odd hf.top f⟩
  rw [Bool.eq_not_of_ne hv]
  simp [he]

end EvenRim

end Directions
