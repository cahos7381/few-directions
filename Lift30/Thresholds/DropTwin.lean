/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropRealization
public import Directions.NearMinimum.TwinTest

/-!
# The arithmetic of two opposite intersections of tangents
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal
variable {t n m : ℕ} {p z w : ℂ} {K : IntermediateField ℚ ℝ}
    {P : Finset ℂ} {F : PlaneMap}

theorem twin_mem (hv : Twin.Valid t p) (hw : IsPrimitiveRoot w t)
    (hz : z ∈ Twin.config t p) : z ∈ cyclo w := by
  obtain ⟨a,ha,b,hb,hn,ha',hb'⟩ := hv.contacts
  have h₀ : a+b ≠ 0 := mt add_eq_zero_iff_eq_neg.mp (ha'.not_opposite hb' hn)
  have hp : p = 2*(a*b)/(a+b) := by
    rw [eq_div_iff h₀,mul_comm]
    exact ha'.centre_eq hb' hn
  have ha'' := root_mem_cyclo hv.pos hw ha
  have hb'' := root_mem_cyclo hv.pos hw hb
  have hp' : p ∈ cyclo w := hp ▸ (cyclo w).div_mem
    ((cyclo w).mul_mem (by norm_num) ((cyclo w).mul_mem ha'' hb'')) ((cyclo w).add_mem ha'' hb'')
  rcases Twin.mem.mp hz with rfl|rfl|hr
  · exact (cyclo w).neg_mem hp'
  · exact hp'
  exact root_mem_cyclo hv.pos hw hr

theorem twin_chart (hv : Twin.Valid t p) (ha : Admissible K t) :
    ∃ F : PlaneMap, ∀ z∈(Twin.config t p).image F, PointOver K z := by
  obtain ⟨_,w,hw,hr⟩ := ha
  obtain ⟨F,hF⟩ := chart_of_root hv.size hw hr
  refine ⟨F,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hF x (twin_mem hv hw hx)

theorem twin_admissible (hv : Twin.Valid t p) (ht : 4 ≤ t)
    (hp : Over K P) (he : P.image F = Twin.config t p) : Admissible K t := by
  let w := exp (2*Real.pi*I/t)
  have hw : IsPrimitiveRoot w t := isPrimitiveRoot_exp t (by omega)
  have hr : roots t ⊆ codes (P.image F) := by
    rw [he,hv.codes_eq]
    exact subset_union_left
  have ha (i : ℕ) : w^i*1 ∈ codes (P.image F) := by
    rw [mul_one]
    apply hr
    rw [mem_roots hv.pos,←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  exact ⟨ht,w,hw,hp.trace F (hw.ne_zero (by omega)) (hw.ne_one (by omega))
    (hr (one_mem_roots hv.pos)) (by simpa using ha 1) (ha 2) (ha 3)⟩

theorem twin_field (hn : 9 ≤ n) (hm : m+6=2*n) (he : Even n)
    (ha : Admissible K (n-2)) : FieldCount K n m := by
  let t := n-2
  have ht : t+2 = n := by unfold t;omega
  have he' : Even t := by rw [Nat.even_iff] at he ⊢;omega
  have hv : Twin.Valid t (Twin.pole t 1) := Twin.Admissible.valid (h:=t) (r:=1)
    ⟨⟨by decide,by omega⟩,he',by decide,by omega⟩
  obtain ⟨F,hF⟩ := twin_chart hv ha
  have hc := hv.direction_count
  rw [hv.card] at hc
  refine ⟨_,by rw [card_image_of_injective _ F.injective,hv.card,ht],
    no_three_iff.mpr (hv.general.image_affine F),hF,?_⟩
  rw [card_slopes,card_lines_affine]
  omega

end Directions.BandGap.Lift.Drop
