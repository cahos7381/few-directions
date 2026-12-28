module

public import Directions.Occupancy.TangentChords
public import Directions.Occupancy.Filling
public import Directions.Occupancy.RobustHull

/-!
# Points between two contacts

The open arc cut off by the polar of an exterior point lies inside
the triangle formed by the exterior point and the two contacts.
An explicit convex combination avoids any assumption on arcs that
might have lost vertices.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

variable {P : Finset ℂ} {t u x p z : ℂ}

theorem proj_swap (x y : ℂ) : (x*conj y).re = (y*conj x).re := by
  simp only [mul_re,conj_re,conj_im]
  ring

theorem projected_sq (hx : ‖x‖ = 1) (p : ℂ) :
    (x*conj p).re^2 + (x*conj p).im^2 = ‖p‖^2 := by
  rw [pow_two,pow_two,← normSq_apply,normSq_eq_norm_sq,norm_mul,hx,norm_conj,one_mul]

theorem contact (ht : ‖t‖ = 1) : Touch p t ↔ (t*conj p).re = 1 := by
  have h : t*conj p + conj (t*conj p) = ((2*(t*conj p).re : ℝ) : ℂ) := add_conj _
  rw [map_mul,conj_conj] at h
  have he : t*conj p + conj t*p = 2 ↔ (t*conj p).re = 1 := by
    rw [h]
    constructor
    · intro a
      have : 2*(t*conj p).re = (2 : ℝ) := by exact_mod_cast a
      linarith
    intro a
    rw [a,mul_one]; norm_num
  rw [← he,Touch]
  constructor
  · intro a
    apply mul_left_cancel₀ (unit_ne ht)
    linear_combination a + p*unit_conj ht
  intro a
  linear_combination t*a - p*unit_conj ht

theorem Touch.outside (ht : Touch p t) (hu : ‖t‖ = 1) (hp : ‖p‖ ≠ 1) : 1 < ‖p‖ := by
  have h := (abs_le.mp (projection_le hu (conj p))).2
  rw [norm_conj,(contact hu).mp ht] at h
  exact h.lt_of_ne hp.symm

theorem Touch.neg (ht : Touch p t) : Touch (-p) (-t) := by
  unfold Touch at *
  rw [map_neg]
  linear_combination -ht

theorem weighted_chord {a b d : ℝ} (ha : 0 < a) (he : (a+1)^2+b^2 = 1+d^2) :
    0 < d^2 ∧ 0 < d^2-a ∧ 0 ≤ d^2-a+b*d ∧ 0 ≤ d^2-a-b*d := by
  have hpos : 0 < d^2-a := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hh : (d^2-a)^2-(b*d)^2 = a^2*(1+d^2) := by linear_combination -d^2*he
  have hnn : 0 ≤ (d^2-a)^2-(b*d)^2 := by rw [hh]; positivity
  have hle : |b*d| ≤ d^2-a := by
    rw [← sq_le_sq₀ (abs_nonneg _) hpos.le, sq_abs]
    linarith
  exact ⟨by linarith,hpos,by linarith [(abs_le.mp hle).1],by linarith [(abs_le.mp hle).2]⟩

theorem behind (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u)
    (ht' : ‖t‖ = 1) (hu' : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (hp : ‖p‖ ≠ 1) (hd : 1 < (x*conj p).re) (hm : p ∈ P)
    (hm₁ : t ∈ P) (hm₂ : u ∈ P) : ¬Vertex P x := by
  let a := (x*conj p).re-1
  let b := (x*conj p).im
  let d := (t*conj p).im
  have ha : 0 < a := sub_pos.mpr hd
  have htr := (contact ht').mp ht
  have hur := (contact hu').mp hu
  have hti : (t*conj p).im = d := rfl
  have hui : (u*conj p).im = -d := by
    have he := congrArg Complex.im (ht.polar hu hn)
    rw [add_mul,add_im,hti] at he
    rw [show (2 : ℂ).im = 0 by norm_num] at he
    linarith
  have hpp : ‖p‖^2 = 1+d^2 := by
    rw [← projected_sq ht' p,htr,one_pow]
  have hpr : (p*conj p).re = 1+d^2 := by rw [Complex.mul_conj',← ofReal_pow,ofReal_re,hpp]
  have hpi : (p*conj p).im = 0 := by rw [Complex.mul_conj',← ofReal_pow,ofReal_im]
  have hxr : (x*conj p).re = a+1 := (sub_add_cancel ..).symm
  have hxi : (x*conj p).im = b := rfl
  obtain ⟨hd2,hk,hA,hB⟩ := weighted_chord (a := a) (b := b) (d := d) ha
    (by rw [← hpp,← hxr,← hxi,projected_sq hx])
  have hd0 : d ≠ 0 := fun e => hd2.ne' (by rw [e]; norm_num)
  let A := (d^2-a+b*d)/(2*(d^2-a))
  let B := (d^2-a-b*d)/(2*(d^2-a))
  have hab : A+B=1 := by unfold A B; field_simp; ring
  have hmi : A*d+B*(-d) = b*d^2/(d^2-a) := by unfold A B; field_simp; ring
  have hch : A • t + B • u ∈ convexHull ℝ (P : Set ℂ) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ hm₁) (subset_convexHull ℝ _ hm₂)
      (div_nonneg hA (by positivity)) (div_nonneg hB (by positivity)) hab
  intro hv
  have hp0 := norm_pos_iff.mp (zero_lt_one.trans (ht.outside ht' hp))
  apply hp
  suffices h : p = x by rwa [h]
  apply hv.2 (subset_convexHull ℝ _ hm) hch
  refine ⟨a/d^2,(d^2-a)/d^2,div_pos ha hd2,div_pos hk hd2,
    by rw [← add_div,add_sub_cancel,div_self hd2.ne'],?_⟩
  apply mul_right_cancel₀ (show conj p ≠ 0 by simpa using hp0)
  simp only [add_mul,smul_mul_assoc]
  apply Complex.ext
  · simp only [add_re,smul_re,smul_eq_mul,hpr,htr,hur,hxr,mul_one,hab]
    field_simp
    ring
  simp only [add_im,smul_im,smul_eq_mul,hpi,hti,hui,hxi,mul_zero,zero_add,hmi]
  field_simp

theorem vertex_axis (hg : General P) (hx : x ∈ P) (hz : z ≠ 0)
    (hm : ∀ y ∈ P, (y*conj z).re ≤ (x*conj z).re) : Vertex P x := by
  let F := multiplyBy (conj z) (by simpa using hz)
  apply (vertex_iff F).mp
  apply (hg.image_affine F).vertex_max (mem_image_of_mem _ hx)
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  change (conj z*y).re ≤ (conj z*x).re
  rw [mul_comm _ y,mul_comm _ x]
  exact hm y hy

end Chord

end Directions
