/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalTransport
/-!
# The real affine realization of the field-valued row
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank LatticeGap

variable {K : IntermediateField ℚ ℝ} {p : Profile}

theorem inverse_chart (m : Matrix ℝ) (a : ℝ) (ha : a ≠ 0) :
    ∃ C : Chart, ∀ x y : ℝ × ℝ, y = a • act m x →
      x.1 = C.a*y.1 + C.b*y.2 ∧ x.2 = C.c*y.1 + C.d*y.2 := by
  let d := a*determinant m
  have hd : d ≠ 0 := mul_ne_zero ha (determinant_ne m)
  refine ⟨⟨m.val.2.2/d,-m.val.1.2/d,-m.val.2.1/d,m.val.1.1/d,?_⟩,?_⟩
  · have he : m.val.2.2/d*(m.val.1.1/d)-(-m.val.1.2/d)*(-m.val.2.1/d) =
        determinant m / d^2 := by unfold determinant;ring
    rw [he]
    exact div_ne_zero (determinant_ne m) (pow_ne_zero _ hd)
  rintro x _ rfl
  simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> field_simp <;> unfold d determinant <;> ring

theorem Known.realize [NumberField K] (h : Known K p) :
    ∃ C : Chart, ∃ b : ℂ, Tail.Represents K.val (point K p) p.V p.U C b := by
  obtain ⟨a,ha,hA⟩ := h.recover
  obtain ⟨C,hC⟩ := inverse_chart (frame p 0) a ha
  have he (i : ℤ) := hC _ _ (hA i)
  simp only [image,xy,Prod.fst_sub,Prod.snd_sub,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at he
  refine ⟨C,⟨p.V 0,p.U 0⟩,⟨fun i => ?_,fun i => ?_⟩⟩
  · rw [add_assoc,←(he i).1,add_sub_cancel]
  rw [add_assoc,←(he i).2,add_sub_cancel]

theorem Known.free [NumberField K] (h : Known K p) : Tail.Free (point K p) := by
  obtain ⟨C,b,hC⟩ := h.realize
  exact hC.free h.input

end Directions.BandGap.Lift.Projective
