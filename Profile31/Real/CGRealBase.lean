/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGPlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Real templates, viewed inside the complex affine plane. -/

def RealTemplate (T : Finset Point) : Prop := ∀ p∈T, p.1.im=0 ∧ p.2.im=0

def liftPoint (p : ℝ × ℝ) : Point := (p.1,p.2)

def liftTemplate (T : Finset (ℝ × ℝ)) : Finset Point := T.image liftPoint

theorem liftPoint_injective : Function.Injective liftPoint := by
  intro p q h
  exact Prod.ext (Complex.ofReal_injective (Prod.mk.inj h).1)
    (Complex.ofReal_injective (Prod.mk.inj h).2)

theorem lift_card (T : Finset (ℝ × ℝ)) : (liftTemplate T).card=T.card :=
  card_image_of_injective _ liftPoint_injective

theorem real_lift (T : Finset (ℝ × ℝ)) : RealTemplate (liftTemplate T) := by
  intro p hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  simp [liftPoint]

theorem lift_re {T : Finset Point} (hT : RealTemplate T) :
    liftTemplate (T.image (fun p => (p.1.re,p.2.re)))=T := by
  rw [liftTemplate,image_image]
  refine (image_congr ?_).trans image_id
  intro p hp
  obtain ⟨hx,hy⟩ := hT p hp
  exact Prod.ext (Complex.ext rfl hx.symm) (Complex.ext rfl hy.symm)

end Directions.Critical.ComplexGap.RealModel
