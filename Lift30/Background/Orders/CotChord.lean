module

public import Lift30.Background.Orders.CotLift

/-!
# A tangent and a unique secant through a point off a regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

open Chord Apex

variable {p x y z w : ℂ} {n h j : ℕ}

theorem through_rel (ht : Touch p 1) (hs : Through p x y) (hu : Through p z w)
    (hz : z ≠ 0) (hw : w ≠ 0) : rel x y z⁻¹ w⁻¹ = 0 := by
  unfold Touch at ht
  unfold Through at hs hu
  unfold rel
  field_simp
  linear_combination (1-x*y)*hu - (1-z*w)*hs - (z*w-x*y)*ht

theorem through_product (ht : Touch p 1) (hs : Through p x y) (hx : x ≠ 1)
    (hy : y ≠ 1) : x*y ≠ 1 := by
  intro h
  apply mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  unfold Touch at ht
  unfold Through at hs
  linear_combination hs-ht+(1-conj p)*h

/-- Every chord (including a double point for a tangent) of the regular
polygon through p shares one of the three prescribed vertices. -/
theorem unique (hh : 0 < h) (hp : ‖p‖ ≠ 1) (ht : Touch p 1)
    (hx : x ∈ roots (2*h)) (hy : y ∈ roots (2*h)) (hs : Through p x y)
    (hx' : x^h ≠ 1) (hy' : y^h ≠ 1) (hne : x^2 ≠ y^2)
    (hl : ∀ q : ℕ, 0 < q → q ≤ 256 → x^(210*q) = 1 → y^(210*q) ≠ 1)
    (hz : z ∈ roots (2*h)) (hw : w ∈ roots (2*h)) (hu : Through p z w) :
    z = 1 ∨ z = x ∨ z = y := by
  by_contra! hn
  have h : 0 < 2 * h := by omega
  have hx₁ : x ≠ 1 := fun e => hx' (by rw [e,one_pow])
  have hy₁ : y ≠ 1 := fun e => hy' (by rw [e,one_pow])
  have hw₁ : w ≠ 1 := by
    rintro rfl
    exact hn.1 (through_unique hp norm_one hu.swap ht)
  have hwx : w ≠ x := by
    rintro rfl
    exact hn.2.2 (through_unique hp (roots_unit h hx) hu.swap hs)
  have hwy : w ≠ y := by
    rintro rfl
    exact hn.2.1 (through_unique hp (roots_unit h hy) hu.swap hs.swap)
  have hz₀ := unit_ne (roots_unit h hz)
  have hw₀ := unit_ne (roots_unit h hw)
  have hr := through_rel ht hs hu hz₀ hw₀
  obtain ⟨q,hq,hq',he,he',_⟩ := bounded h (edge_root h)
    ((mem_roots h).mp hx) ((mem_roots h).mp hy)
    ((mem_roots h).mp (inv_mem_roots h hz)) ((mem_roots h).mp (inv_mem_roots h hw))
    hx' hy' hne (by simpa using hn.1) (by simpa using hw₁)
    ⟨through_product ht hs hx₁ hy₁,
      by rw [←div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hz₀];exact hn.2.1.symm,
      by rw [←div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hw₀];exact hwx.symm,
      by rw [←div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hz₀];exact hn.2.2.symm,
      by rw [←div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hw₀];exact hwy.symm,
      by rw [←mul_inv,ne_eq,inv_eq_one];exact through_product ht hu hn.1 hw₁⟩ hr
  exact hl q hq hq' he he'


theorem nonsquare {g : ℂ} (hh : 0 < h) (hg : IsPrimitiveRoot g (2*h))
    (hj : Odd j) : (g^j)^h ≠ 1 := by
  rw [←pow_mul,ne_eq,hg.pow_eq_one_iff_dvd,mul_dvd_mul_iff_right hh.ne']
  obtain ⟨k,hk⟩ := hj
  omega

theorem different_sq {g : ℂ} (hn : 4 < n) (hg : IsPrimitiveRoot g n) (j : ℕ) :
    (g^j)^2 ≠ (g^(j+2))^2 := by
  intro he
  apply hg.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) hn
  rw [pow_add,mul_pow,←pow_mul g 2] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero j (hg.ne_zero (by omega))))
  rw [mul_one]
  exact he.symm

/-- At an odd separation from the tangent point, the chord skipping one
vertex admits no second chord through its intersection with that tangent.
The statement excludes further tangencies too. -/
theorem skip_one (hn : 107520 < n) (he : Even n) (hj : Odd j)
    (hp : ‖p‖ ≠ 1) (ht : Touch p 1)
    (hs : Through p (edge n ^ j) (edge n ^ (j+2)))
    (hz : z ∈ roots n) (hw : w ∈ roots n) (hu : Through p z w) :
    z = 1 ∨ z = edge n ^ j ∨ z = edge n ^ (j+2) := by
  obtain ⟨h,rfl⟩ := even_iff_two_dvd.mp he
  have hh : 0 < h := by omega
  have hN : 0 < 2*h := by omega
  have hg := edge_root hN
  refine unique hh hp ht (Twin.edge_pow hN j) (Twin.edge_pow hN _) hs
    (nonsquare hh hg hj) (nonsquare hh hg (by obtain ⟨k,hk⟩ := hj;exact ⟨k+1,by omega⟩))
    (different_sq (by omega) hg _) ?_ hz hw hu
  intro q hq hq' hx hy
  rw [pow_add,mul_pow,hx,one_mul,←pow_mul] at hy
  exact hg.pow_ne_one_of_pos_of_lt (by omega : 2*(210*q) ≠ 0) (by omega) hy

end Cot

end Directions
