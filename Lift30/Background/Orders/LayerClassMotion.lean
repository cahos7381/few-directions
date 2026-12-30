module

public import Lift30.Background.Orders.LayerClassEquiv

/-!
# All affine automorphisms of a stack of regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals

open Turn.Neck


def motions (g : ℂ) (h k : ℕ) : Finset PlaneMap :=
  (roots h).image Symmetry.rotation ∪
    (roots h).image (fun u => Symmetry.reflection (u*g^(k-1)))

theorem Stack.mirror (o : Stack g h k) :
    shift z (layers g h k)⁻¹=layers g h k ↔ z/g^(k-1)∈roots h := by
  rw [←o.rotation]
  have h : shift (z/g^(k-1)) (layers g h k) = shift z (layers g h k)⁻¹ := by
    calc
      _ = shift (z/g^(k-1)) (shift (g^(k-1)) (layers g h k)⁻¹) := by rw [o.reflect]
      _ = _ := by rw [shift_comp,div_mul_cancel₀ _ (pow_ne_zero _ o.nonzero)]
  rw [h]

theorem Stack.actions (o : Stack g h k) :
    automorphisms (layers g h k)=↑(motions g h k) := by
  have hu := o.model.unit
  have hg := pow_ne_zero (k-1) o.nonzero
  ext F
  change (layers g h k).image F=layers g h k ↔ F∈motions g h k
  rw [motions,mem_union,mem_image,mem_image]
  constructor
  · intro hF
    have hf : ∀ x∈layers g h k, ‖F x‖=1 := fun _ hx => hu _ (hF ▸ mem_image_of_mem _ hx)
    have hc := fixed_centre F o.big hu hf
    have hz : F 1≠0 := hc ▸ F.injective.ne one_ne_zero
    rcases Symmetry.orthogonal F hc o.big hu hf with he|he
    · exact .inl ⟨_,o.rotation.mp (by rw [shift_rotate hz,←he,hF]),he.symm⟩
    right
    refine ⟨_,(o.mirror (z:=F 1)).mp ?_,?_⟩
    · rw [shift_reflect hu hz,←he,hF]
    rw [div_mul_cancel₀ _ hg,←he]
  rintro (⟨u,hm,rfl⟩|⟨u,hm,rfl⟩)
  · rw [←shift_rotate (unit_ne (roots_unit o.pos hm)),o.rotation]
    exact hm
  rw [←shift_reflect hu (mul_ne_zero (unit_ne (roots_unit o.pos hm)) hg),o.mirror,
    mul_div_cancel_right₀ _ hg]
  exact hm

end Turn.Wheel

end Directions
