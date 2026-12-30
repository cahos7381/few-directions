/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedPeak
/-!
# Cross ratios of corresponding pairs in two complete orbits
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

theorem axes_primitive (ha : Admissible K t) (hw : IsPrimitiveRoot w t) :
    w.re∈K ∧ w.im^2∈K ∧ Axes K w.im w := by
  have ht : 0<t := by have := ha.1;omega
  have hr := (realCyclo_le ha hw) (IntermediateField.mem_adjoin_simple_self ℚ (2*w.re))
  have he := K.div_mem hr (show (2:ℝ)∈K by norm_num)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at he
  refine ⟨he,?_,he,1,K.one_mem,by simp⟩
  have hn := Complex.normSq_eq_norm_sq w
  rw [roots_unit ht ((mem_roots ht).mpr hw.pow_eq_one),one_pow,Complex.normSq_apply] at hn
  rw [show w.im^2=1-w.re*w.re by nlinarith]
  exact K.sub_mem K.one_mem (K.mul_mem he he)

theorem roots_axes (ha : Admissible K t) (hw : IsPrimitiveRoot w t)
    (hx : x∈roots t) : Axes K w.im x := by
  have ht : 0<t := by have := ha.1;omega
  exact axes_cyclo (roots_unit ht ((mem_roots ht).mpr hw.pow_eq_one))
    (axes_primitive ha hw).1 (root_mem_cyclo ht hw hx)

theorem ratio_square (hz : z≠0) (hw : w≠0) (hn : w≠1) (hx : x≠0) :
    Arithmetic.ratio z (w*z) (x*z) (w*(x*z)) * (w+w⁻¹-2) + 2 = x+x⁻¹ := by
  have h := sub_ne_zero.mpr hn
  rw [Arithmetic.ratio,show w*z-z=(w-1)*z by ring,
    show w*(x*z)-x*z=(w-1)*(x*z) by ring]
  field_simp
  ring

theorem real_square (hp : Over K P) (F : PlaneMap) (hw : ‖w‖=1) (hn : w≠1)
    (hr : w.re∈K) (hx : ‖x‖=1) (ha : z∈codes (P.image F))
    (hb : w*z∈codes (P.image F)) (hc : x*z∈codes (P.image F))
    (hd : w*(x*z)∈codes (P.image F)) : x.re∈K := by
  obtain ⟨r,hy,he⟩ := hp.cross F ha hb hc hd
  have hf := ratio_square (unit_ne (codes_unit ha)) (unit_ne hw) hn (unit_ne hx)
  rw [←he,Complex.inv_eq_conj hw,Complex.add_conj,
    Complex.inv_eq_conj hx,Complex.add_conj] at hf
  have h₂ : (2:ℝ)∈K := by norm_num
  have h₁ : r * (2*w.re-2) + 2 = 2*x.re := by exact_mod_cast hf
  have hj := K.div_mem (K.add_mem (K.mul_mem hy (K.sub_mem (K.mul_mem h₂ hr) h₂)) h₂) h₂
  rwa [h₁,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at hj

theorem axes_of_mul_re (ha : Admissible K t) (hw : IsPrimitiveRoot w t)
    (hr : x.re∈K) (hs : (w*x).re∈K) : Axes K w.im x := by
  obtain ⟨he,hu,_⟩ := axes_primitive ha hw
  have hi := primitive_im (by have := ha.1;omega) hw
  refine ⟨hr,_,K.div_mem (K.sub_mem (K.mul_mem he hr) hs) hu,?_⟩
  rw [Complex.mul_re]
  field_simp
  ring

theorem Peak.square (h : Peak P K q t F) :
    codes (P.image F) = ((P.image F) * (P.image F)).image (-·) := by
  have ht := h.largest.six
  have hb := h.saving
  exact (unit_frame h.unit
    (by rw [card_lines_affine,card_image_of_injective _ F.injective];omega)).1

theorem Peak.product (h : Peak P K q t F) (hx : x∈P.image F) (hy : y∈P.image F) :
    -(x*y)∈codes (P.image F) := by
  rw [h.square]
  exact mem_image_of_mem _ (mul_mem_mul hx hy)

theorem Peak.ratio_axes (h : Peak P K q t F) (hp : Over K P) (hw : IsPrimitiveRoot w t)
    (hx : x∈P.image F) (hy : y∈P.image F) : Axes K w.im (x/y) := by
  have ht := h.largest.six
  have h₀ : 0<t := by omega
  have ha := h.largest.admissible
  have hw' := (mem_roots h₀).mpr hw.pow_eq_one
  have hu := roots_unit h₀ hw'
  have hz := h.product hy hy
  have hwz := h.exact.periodic _ hw' _ hz
  have hi : (x/y)*(-(y*y))∈codes (P.image F) := by
    rw [mul_neg,←mul_assoc,div_mul_cancel₀ _ (unit_ne (h.unit _ hy))]
    exact h.product hx hy
  have hj := h.exact.periodic _ hw' _ hi
  have hxy : ‖x/y‖=1 := by rw [norm_div,h.unit _ hx,h.unit _ hy,div_one]
  have hr := real_square hp F hu (hw.ne_one (by omega)) (axes_primitive ha hw).1 hxy hz hwz hi hj
  refine axes_of_mul_re ha hw hr ?_
  rw [←mul_assoc] at hj
  exact real_square hp F hu (hw.ne_one (by omega)) (axes_primitive ha hw).1
    (by rw [norm_mul,hu,hxy,one_mul]) hz hwz hj (h.exact.periodic _ hw' _ hj)

theorem Peak.torsion (h : Peak P K q t F) (hp : Over K P)
    (hx : x∈P.image F) (hy : y∈P.image F) (hm : 0<m) (he : (x/y)^m=1) :
    (x/y)^t=1 := by
  obtain ⟨_,w,hw,_⟩ := h.largest.admissible
  obtain ⟨_,hu,ha⟩ := axes_primitive h.largest.admissible hw
  exact h.largest.torsion hu hw ha (h.ratio_axes hp hw hx hy) hm he

end Directions.BandGap.Lift.Drop
