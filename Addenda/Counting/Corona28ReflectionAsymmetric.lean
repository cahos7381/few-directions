module

public import Addenda.Counting.Corona28ReflectionNode

/-!
# An asymmetric critical support loses the extra binary choice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem reflected_hole (hk : 0<k) (hd : d∈roots (2*k)) : Reflected (hole k d) := by
  have hp : 0<2*k := by omega
  have hn := unit_ne (roots_unit hp hd)
  have ha := mul_ne_zero hn hn
  refine ⟨_,ha,eq_of_subset_of_card_le ?_
    (by rw [Bands.flip,card_image_of_injective _ (reflect_injective ha)])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hxd,hx⟩ := mem_erase.mp hx
  refine mem_erase.mpr ⟨fun he => hxd ?_,?_⟩
  · exact (mul_left_cancel₀ hn ((div_eq_iff (unit_ne (roots_unit hp hx))).mp he)).symm
  rw [div_eq_mul_inv]
  exact mul_mem_roots hp (mul_mem_roots hp hd hd) (inv_mem_roots hp hx)

theorem reflected_puncture (hk : 0<k) (hs : Punctured T k) : Reflected T := by
  obtain ⟨z,hz,rfl⟩ := hs
  exact (reflected_hole hk (double_root hk (Phase.target_pow hk))).rotate (unit_ne hz)

theorem short_reflected (hu : UnitSet X) (hp : 0<X.card) (hk : X.card≤2) : Reflected X := by
  rcases (show X.card=1 ∨ X.card=2 by omega) with h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    have hx := unit_ne (hu x (mem_singleton_self _))
    exact ⟨x*x,mul_ne_zero hx hx,by simp [Bands.flip,mul_self_div_self]⟩
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  have hx := unit_ne (hu x (by simp))
  have hy := unit_ne (hu y (by simp))
  refine ⟨x*y,mul_ne_zero hx hy,?_⟩
  rw [Bands.flip,image_insert,image_singleton,mul_div_cancel_right₀ _ hy,
    mul_div_cancel_left₀ _ hx,pair_comm]

theorem asymmetric_three (f : Solution X T) (ha : ¬Reflected T) : 3≤X.card := by
  by_contra! hc
  exact ha (reflected_support f (short_reflected f.unit (by have := f.width;omega) (by omega)))

theorem fringe_symmetric_all (w : FringeForm T k q) (hp : 0<q) : Reflected T := by
  obtain ⟨r,_,_,w⟩ := w
  exact RotatedFringe.symmetric w hp

theorem asymmetric_third (f : Solution X T) (hr : RigidChoice T) (ha : ¬Reflected T) :
    (catalogue T).card≤2^(X.card/3) := by
  have hk := asymmetric_three f ha
  have hs : ¬Punctured T X.card := fun s => ha (reflected_puncture (by omega) s)
  by_cases hx : X.card=5
  · have h : (catalogue T).card≤2 :=
      le_of_not_gt fun h => ha (fringe_symmetric_all (quarter_five f hr hs hx h) (by decide))
    rwa [hx,show 5/3=1 by decide,pow_one]
  rcases four_cases f hr hs with ⟨e,b,he,hk',-,-,-,-,-,hc⟩|w|w|hc
  · rw [hc,show X.card/3=e by omega]
    exact words_cap (by omega)
  · exact (ha (fringe_symmetric_all w (by decide))).elim
  · exact (ha (fringe_symmetric_all w (by decide))).elim
  exact hc.trans (Nat.pow_le_pow_right (by decide) (by omega))

end Directions.Corona
