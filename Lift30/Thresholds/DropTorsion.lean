/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropCyclo
/-!
# Recovery of every ratio of normalized points from direction cross ratios
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t q : ℕ} {P : Finset ℂ} {x y z w : ℂ} {K : IntermediateField ℚ ℝ} {F : PlaneMap}

theorem ratio_recover (hz : z ≠ 0) (hw : w ≠ 0) (hn : w ≠ 1) (hs : w^2 ≠ 1)
    (hr : Arithmetic.ratio z (w*z) (w^2*z) (x*z) ∈ cyclo w) : x ∈ cyclo w := by
  let L := cyclo w
  have hmem := mem_cyclo w
  have hs' : w^2 ∈ L := L.pow_mem hmem 2
  by_cases hx : x = w^2
  · exact hx ▸ hs'
  let u := Arithmetic.ratio z (w*z) (w^2*z) (x*z) * (w-1)
  have hu : u ∈ L := L.mul_mem hr (L.sub_mem hmem L.one_mem)
  have he : u * (x-w^2) = (w^2-1)*(x-w) := by
    have h₁ := sub_ne_zero.mpr hn
    have h₂ := sub_ne_zero.mpr hx
    unfold u Arithmetic.ratio
    rw [show w*z-z = (w-1)*z by ring,show x*z-w^2*z = (x-w^2)*z by ring]
    field_simp
  have hv : u ≠ w^2-1 := by
    intro hv
    rw [hv] at he
    have hq := sub_right_injective (mul_left_cancel₀ (sub_ne_zero.mpr hs) he)
    exact hn (mul_left_cancel₀ hw (by rw [mul_one,←sq]; exact hq))
  have hf : x = (u*w^2-(w^2-1)*w)/(u-(w^2-1)) := by
    apply (eq_div_iff (sub_ne_zero.mpr hv)).mpr
    linear_combination he
  rw [hf]
  have hm := L.sub_mem hs' L.one_mem
  exact L.div_mem (L.sub_mem (L.mul_mem hu hs') (L.mul_mem hm hmem)) (L.sub_mem hu hm)

theorem Full.codes_product (h : Full P K q t F) (hx : x ∈ P.image F) (hy : y ∈ P.image F) :
    -(x*y) ∈ codes (P.image F) := by
  have ht := h.large
  by_cases he : x = y
  · subst y
    let w := Complex.exp (2*Real.pi*Complex.I/t)
    have hw : IsPrimitiveRoot w t := Complex.isPrimitiveRoot_exp t (by omega)
    have h₀ : 0<t := by omega
    have hw' := (mem_roots h₀).mpr hw.pow_eq_one
    have hx' := h.periodic _ hw' _ hx
    have hn : w*x ≠ x := fun e => hw.ne_one (by omega)
      (mul_right_cancel₀ (unit_ne (h.unit _ hx)) (e.trans (one_mul x).symm))
    have hr : -(w*x*x) ∈ codes (P.image F) :=
      mem_codes.mpr ⟨_,hx',_,hx,hn,code_chord (h.unit _ hx') (h.unit _ hx) hn⟩
    simpa only [mul_assoc,mul_neg,inv_mul_cancel_left₀ (hw.ne_zero h₀.ne')] using
      (h.exact.periodic _ (inv_mem_roots h₀ hw') _ hr)
  exact mem_codes.mpr ⟨_,hx,_,hy,he,code_chord (h.unit _ hx) (h.unit _ hy) he⟩

variable [FiniteDimensional ℚ K]

theorem Full.trace_field (h : Full P K q t F) (hp : Over K P)
    (hx : x ∈ P.image F) (hw : IsPrimitiveRoot w t) :
    K = IntermediateField.adjoin ℚ ({2*w.re} : Set ℝ) := by
  have ht := h.large
  have h₀ : 0<t := by omega
  have hz := h.codes_product hx hx
  have hw' := (mem_roots h₀).mpr hw.pow_eq_one
  have hb := h.exact.periodic _ hw' _ hz
  have hc (j : ℕ) := h.exact.periodic _ ((mem_roots h₀).mpr
    (show (w^j)^t=1 by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])) _ hz
  obtain ⟨r,hr,he⟩ := hp.trace F (hw.ne_zero h₀.ne') (hw.ne_one (by omega)) hz hb (hc 2) (hc 3)
  have hm : r = 2*w.re := Complex.ofReal_inj.mp (by
    rw [he,Complex.inv_eq_conj (roots_unit h₀ hw'),Complex.add_conj])
  rw [←hm]
  exact h.trace_of_mem hw hr he

theorem Full.cyclo_contains (h : Full P K q t F) (hp : Over K P)
    (hx : x ∈ P.image F) (hw : IsPrimitiveRoot w t) :
    K ≤ IntermediateField.comap (IsScalarTower.toAlgHom ℚ ℝ ℂ) (cyclo w) := by
  have h₀ : 0<t := by have := h.large;omega
  rw [h.trace_field hp hx hw,IntermediateField.adjoin_simple_le_iff]
  change ((2*w.re:ℝ):ℂ) ∈ cyclo w
  have he : ((2*w.re:ℝ):ℂ) = w+w⁻¹ := by
    rw [Complex.inv_eq_conj (roots_unit h₀ ((mem_roots h₀).mpr hw.pow_eq_one)),Complex.add_conj]
  rw [he]
  exact (cyclo w).add_mem (mem_cyclo w) ((cyclo w).inv_mem (mem_cyclo w))

theorem Full.ratio_mem (h : Full P K q t F) (hp : Over K P)
    (hx : x ∈ P.image F) (hy : y ∈ P.image F) (hw : IsPrimitiveRoot w t) :
    x / y ∈ cyclo w := by
  have ht := h.large
  have h₀ : 0<t := by omega
  have hz := h.codes_product hy hy
  have hw' := (mem_roots h₀).mpr hw.pow_eq_one
  have hb := h.exact.periodic _ hw' _ hz
  have hc := h.exact.periodic _ (mul_mem_roots h₀ hw' hw') _ hz
  rw [←sq] at hc
  have hd : (x/y)*(-(y*y)) ∈ codes (P.image F) := by
    rw [mul_neg,←mul_assoc,div_mul_cancel₀ _ (unit_ne (h.unit _ hy))]
    exact h.codes_product hx hy
  obtain ⟨r,hr,he⟩ := hp.cross F hz hb hc hd
  refine ratio_recover (unit_ne (codes_unit hz)) (hw.ne_zero h₀.ne') (hw.ne_one (by omega))
    (hw.pow_ne_one_of_pos_of_lt (by decide) (by omega)) ?_
  rw [←he]
  exact h.cyclo_contains hp hx hw hr

theorem Full.torsion (h : Full P K q t F) (hp : Over K P)
    (hx : x ∈ P.image F) (hy : y ∈ P.image F) {m : ℕ}
    (hm : 0 < m) (he : (x / y)^m = 1) : (x / y)^t = 1 := by
  obtain ⟨ht,w,hw,_⟩ := h.admissible
  exact cyclo_torsion (by omega) h.even hw (h.ratio_mem hp hx hy hw) hm he

end Directions.BandGap.Lift.Drop
