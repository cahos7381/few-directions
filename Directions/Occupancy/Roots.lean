module

public import Directions.Occupancy.Basic

/-!
# Regular polygons and their directions

Here h is the number of points in each of the two rotated regular polygons.
All powers and equalities in the construction are exact.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def roots (h : ℕ) : Finset ℂ := Polynomial.nthRootsFinset h (1 : ℂ)

def layer (h : ℕ) (c : ℂ) : Finset ℂ := (roots h).image (c * ·)

def rim (h : ℕ) : Finset ℂ := roots h ∪ layer h I

def model (h : ℕ) : Finset ℂ := insert 0 (rim h)

def palette (h : ℕ) : Finset ℂ := roots h ∪ layer h (-1) ∪ layer h (-I)

variable {h : ℕ} {x y c : ℂ}

theorem mem_roots (hh : 0 < h) : x ∈ roots h ↔ x ^ h = 1 :=
  Polynomial.mem_nthRootsFinset hh _

theorem card_roots (hh : 0 < h) : (roots h).card = h :=
  (isPrimitiveRoot_exp h hh.ne').card_nthRootsFinset

theorem one_mem_roots (hh : 0 < h) : 1 ∈ roots h := (mem_roots hh).mpr (one_pow h)

theorem roots_unit (hh : 0 < h) (hx : x ∈ roots h) : ‖x‖ = 1 :=
  norm_eq_one_of_pow_eq_one ((mem_roots hh).mp hx) hh.ne'

theorem mul_mem_roots (hh : 0 < h) (hx : x ∈ roots h) (hy : y ∈ roots h) :
    x * y ∈ roots h := by
  rw [mem_roots hh, mul_pow, (mem_roots hh).mp hx, (mem_roots hh).mp hy, mul_one]

theorem inv_mem_roots (hh : 0 < h) (hx : x ∈ roots h) : x⁻¹ ∈ roots h := by
  rw [mem_roots hh, inv_pow, (mem_roots hh).mp hx, inv_one]

theorem mem_layer (hh : 0 < h) (hc : c ≠ 0) :
    x ∈ layer h c ↔ x ^ h = c ^ h := by
  rw [layer, mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mul_pow, (mem_roots hh).mp hu, mul_one]
  · intro hx
    refine ⟨x / c, ?_, mul_div_cancel₀ x hc⟩
    rw [mem_roots hh, div_pow, hx, div_self (pow_ne_zero h hc)]

theorem card_layer (hh : 0 < h) (hc : c ≠ 0) : (layer h c).card = h := by
  rw [layer, card_image_of_injective _ (mul_right_injective₀ hc), card_roots hh]

theorem layer_unit (hh : 0 < h) (hc : ‖c‖ = 1) (hx : x ∈ layer h c) : ‖x‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  rw [norm_mul, hc, roots_unit hh hu, one_mul]

theorem rim_unit (hh : 0 < h) (hx : x ∈ rim h) : ‖x‖ = 1 :=
  (mem_union.mp hx).elim (roots_unit hh) (layer_unit hh norm_I)

theorem zero_notMem_rim (hh : 0 < h) : 0 ∉ rim h :=
  fun hx => unit_ne (rim_unit hh hx) rfl

theorem mem_rim (hh : 0 < h) : x ∈ rim h ↔ x ^ h = 1 ∨ x ^ h = I ^ h := by
  rw [rim, mem_union, mem_roots hh, mem_layer hh I_ne_zero]

theorem mem_palette (hh : 0 < h) (ho : Odd h) :
    x ∈ palette h ↔ (x ^ h = 1 ∨ x ^ h = -1) ∨ x ^ h = -(I ^ h) := by
  rw [palette, mem_union, mem_union, mem_roots hh, mem_layer hh (neg_ne_zero.mpr one_ne_zero),
    mem_layer hh (neg_ne_zero.mpr I_ne_zero), ho.neg_one_pow, ho.neg_pow]

theorem rot_sq (ho : Odd h) : (I ^ h) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm h 2, pow_mul, I_sq, ho.neg_one_pow]

theorem rot_ne_one (ho : Odd h) : I ^ h ≠ 1 := by
  intro he
  have hs := rot_sq ho
  rw [he] at hs
  norm_num at hs

theorem rot_ne_neg_one (ho : Odd h) : I ^ h ≠ -1 := by
  intro he
  have hs := rot_sq ho
  rw [he] at hs
  norm_num at hs

theorem rim_no_opposite (hh : 0 < h) (ho : Odd h) (hx : x ∈ rim h) : -x ∉ rim h := by
  rw [mem_rim hh, ho.neg_pow]
  rcases (mem_rim hh).mp hx with h1 | h1
  · rw [h1]
    exact not_or.mpr ⟨by norm_num, (rot_ne_neg_one ho).symm⟩
  · rw [h1]
    exact not_or.mpr ⟨fun h2 => rot_ne_neg_one ho (neg_eq_iff_eq_neg.mp h2),
      fun h2 => pow_ne_zero h I_ne_zero (neg_eq_self.mp h2)⟩

theorem roots_disjoint_layer (hh : 0 < h) (hc : c ≠ 0) (he : c ^ h ≠ 1) :
    Disjoint (roots h) (layer h c) := by
  refine disjoint_left.mpr fun x hx hy => he ?_
  exact ((mem_layer hh hc).mp hy).symm.trans ((mem_roots hh).mp hx)

theorem card_rim (hh : 0 < h) (ho : Odd h) : (rim h).card = 2 * h := by
  rw [rim, card_union_of_disjoint (roots_disjoint_layer hh I_ne_zero (rot_ne_one ho)),
    card_roots hh, card_layer hh I_ne_zero, two_mul]

theorem card_model (hh : 0 < h) (ho : Odd h) : (model h).card = 2 * h + 1 := by
  rw [model, card_insert_of_notMem (zero_notMem_rim hh), card_rim hh ho]

theorem card_palette (hh : 0 < h) (ho : Odd h) : (palette h).card = 3 * h := by
  have ha : (-1 : ℂ) ≠ 0 := by norm_num
  have hb := neg_ne_zero.mpr I_ne_zero
  have hd : Disjoint (roots h ∪ layer h (-1)) (layer h (-I)) := by
    rw [disjoint_union_left]
    refine ⟨roots_disjoint_layer hh hb ?_, disjoint_left.mpr fun x hx hy => ?_⟩
    · rw [ho.neg_pow]
      exact fun he => rot_ne_neg_one ho (neg_eq_iff_eq_neg.mp he)
    · have he := ((mem_layer hh ha).mp hx).symm.trans ((mem_layer hh hb).mp hy)
      rw [ho.neg_one_pow, ho.neg_pow, neg_inj] at he
      exact rot_ne_one ho he.symm
  rw [palette, card_union_of_disjoint hd,
    card_union_of_disjoint (roots_disjoint_layer hh ha (by rw [ho.neg_one_pow]; norm_num)),
    card_roots hh, card_layer hh ha, card_layer hh hb]
  omega

theorem exists_root_sq_ne_one (hh : 3 ≤ h) :
    ∃ ζ ∈ roots h, ζ ^ 2 ≠ 1 := by
  have hp := isPrimitiveRoot_exp h (by omega)
  exact ⟨_, (mem_roots (by omega : 0 < h)).mpr hp.pow_eq_one,
    hp.pow_ne_one_of_pos_of_lt (by decide) hh⟩

theorem exists_pair (hh : 3 ≤ h) (hx : x ∈ roots h) :
    ∃ u ∈ roots h, ∃ v ∈ roots h, u ≠ v ∧ u * v = x := by
  have h0 : 0 < h := by omega
  by_cases he : x = 1
  · obtain ⟨ζ, hζ, hsq⟩ := exists_root_sq_ne_one hh
    have hm := mul_inv_cancel₀ (unit_ne (roots_unit h0 hζ))
    exact ⟨ζ, hζ, ζ⁻¹, inv_mem_roots h0 hζ,
      fun he' => hsq (by rw [pow_two]; exact (congrArg (ζ * ·) he').trans hm), hm.trans he.symm⟩
  exact ⟨x, hx, 1, one_mem_roots h0, he, mul_one _⟩

end Directions
