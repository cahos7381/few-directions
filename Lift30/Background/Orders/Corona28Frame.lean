module

public import Lift30.Background.Orders.Corona28Period

/-!
# A direction-preserving normalization

Only a translation and a positive real homothety are required once
concyclicity in the measured coordinates has been proved.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

variable {P Q R S D : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}

theorem Round.normalize (he : Round P) :
    ∃ F : PlaneMap, DiscType (P.image F) ∧ codes (P.image F) = codes P := by
  obtain ⟨u,v,hu,hv⟩ := he
  have hr : ‖u‖≠0 := norm_ne_zero_iff.mpr hu
  let d : ℂ := (‖u‖:ℂ)/u
  have hd : ‖d‖=1 := by
    rw [show d = _ from rfl,norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg u),div_self hr]
  obtain ⟨L,hL⟩ := Sight.plane (v:=d*v) (ofReal_ne_zero.mpr hr)
  refine ⟨L,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hd' : d*u = (‖u‖:ℂ) := div_mul_cancel₀ _ hu
    rw [hL,←hd',mul_assoc,←mul_add]
    rcases hv _ hy with h0|h1
    · exact .inl (by rw [h0,mul_zero])
    exact .inr (by rw [norm_mul,hd,h1,one_mul])
  rw [codes_affine,codes]
  refine image_congr fun x _ => ?_
  rw [hL,hL,add_sub_add_left_eq_sub,←mul_sub,←real_smul,code_smul _ hr]

theorem bands_frame (hg : General P) (hn : 2000≤P.card)
    (hm : (lines P).card+7 ≤ 2*P.card) (hh : 0<h)
    (hk : (2*bands P h)^3*Sight.constant < P.card) :
    ∃ F : PlaneMap, DiscType (P.image F) ∧ codes (P.image F)=codes P ∧
      codes P=(((P.image F).erase 0)*((P.image F).erase 0)).image (-·) := by
  obtain ⟨F,hf,he⟩ := (bands_round hg hn hh hk).normalize
  exact ⟨F,hf,he,he.symm.trans (disc_frame (hg.image_affine F) hf
    (by rw [card_lines_affine,card_image_of_injective _ F.injective];exact hm)).1⟩

/-- The period bound for fixed directions. The centre, if present, is
accounted for separately. -/
theorem round_order (hg : General P) (he : Round P) (hm : (lines P).card+7≤2*P.card) :
    ∃ h, Exact (codes P) h ∧ 2*P.card ≤ (lines P).card+h+2 := by
  obtain ⟨F,hF,hc⟩ := he.normalize
  have hi := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  obtain ⟨_,h,hu,hn⟩ := disc_frame (hg.image_affine F) hF (by omega)
  rw [hc] at hu
  have hh : (P.image F).card-1 ≤ ((P.image F).erase 0).card := pred_card_le_card_erase
  exact ⟨h,hu,by omega⟩

/-- In metric coordinates the exact period is already visible in the
original direction codes. -/
theorem round_capacity (hg : General P) (he : Round P)
    (hm : (lines P).card+7 ≤ 2*P.card) (hh : 0<h) (hp : Exact (codes P) h) :
    2*P.card ≤ (lines P).card+h+2 := by
  obtain ⟨k,hk,hc⟩ := round_order hg he hm
  have hu : Congruent (codes P) (codes P) := ⟨1,norm_one,.inl (by simp)⟩
  obtain rfl := hu.order hh (by omega) hp hk
  exact hc

end Directions.Corona

