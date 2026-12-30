/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropFive
/-!
# Arithmetic of the pentagon colouring at the odd boundary
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal Pentagon

variable {n m t : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}
    {p z : ℂ}

theorem orbit_admissible (hp : Over K P) (F : PlaneMap) (ht : 4 ≤ t)
    (hz : ∀ a∈roots t, a*z ∈ codes (P.image F)) : Admissible K t := by
  let w := exp (2*Real.pi*I/t)
  have hw : IsPrimitiveRoot w t := isPrimitiveRoot_exp t (by omega)
  have h₀ : 0<t := by omega
  have ha (j : ℕ) : w^j ∈ roots t :=
    (mem_roots h₀).mpr (by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
  exact ⟨ht,w,hw,hp.trace F (hw.ne_zero (by omega)) (hw.ne_one (by omega))
    (by simpa using hz 1 (one_mem_roots h₀)) (hz w (by simpa using ha 1))
    (hz _ (ha 2)) (hz _ (ha 3))⟩

theorem pentagon_admissible (hg : General P) (hp : Over K P)
    (hc : p ∈ P) (he : CentredEllipse P p) (hn : 275 ≤ P.card)
    (hm : (lines P).card + 4 = 2*P.card) (ho : Odd P.card) :
    5 ∣ P.card ∧ Admissible K P.card := by
  obtain ⟨hd,F,f,_,hf,hF⟩ := centred_four_odd hg hc he hn hm ho
  refine ⟨hd,orbit_admissible hp F (z:=1) (by omega) ?_⟩
  intro a ha
  rw [mul_one,hF,hf.codes_eq ho hd (by omega)]
  exact mem_union_left _ ha

theorem pentagon_field (hn : 5 < n) (hm : m+4=2*n) (ho : Odd n)
    (hd : 5 ∣ n) (ha : Admissible K n) : FieldCount K n m := by
  obtain ⟨_,w,hw,hr⟩ := ha
  obtain ⟨F,hF⟩ := chart_of_root (by omega) hw hr
  let g := exp (2*Real.pi*I/5)
  let f := standard g
  have hf : Paint n f := standard_paint ho (isPrimitiveRoot_exp 5 (by decide))
  obtain ⟨hg,-,hl⟩ := hf.valid ho hd hn
  refine ⟨(shape n f).image F,by rw [card_image_of_injective _ F.injective,shape_size ho],
    no_three_iff.mpr (hg.image_affine F),?_,by rw [card_slopes,card_lines_affine,hl];omega⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  apply hF
  rcases mem_insert.mp hx with rfl|hx
  · exact (cyclo w).zero_mem
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hy' := root_mem_cyclo ho.pos hw (mem_erase.mp hy).2
  unfold pick
  split
  · exact hy'
  exact (cyclo w).neg_mem hy'

end Directions.BandGap.Lift.Drop
