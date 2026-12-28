module

public import Directions.Conic.TypeUnique

/-!
# One real number distinguishes affine classes within each family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem cos_iff (hw : ‖w‖=1) (hg : ‖g‖=1) : w.re=g.re ↔ w=g ∨ w=g⁻¹ := by
  rw [←conj_unit hg]
  constructor
  · intro he
    have h₁ := normSq_eq_norm_sq w
    have h₂ := normSq_eq_norm_sq g
    rw [hw,normSq_apply,he] at h₁
    rw [hg,normSq_apply] at h₂
    obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp (show w.im^2=g.im^2 by nlinarith)
    · exact .inl (Complex.ext he h)
    exact .inr (Complex.ext he (by rw [conj_im,h]))
  rintro (rfl|h)
  · rfl
  rw [h,conj_re]

theorem double_cos (hw : ‖w‖=1) (hg : ‖g‖=1) :
    (w^2).re=(g^2).re ↔ |w.re|=|g.re| := by
  have h₁ := normSq_eq_norm_sq w
  have h₂ := normSq_eq_norm_sq g
  rw [hw,normSq_apply] at h₁
  rw [hg,normSq_apply] at h₂
  rw [pow_two,pow_two,mul_re,mul_re,←sq_eq_sq_iff_abs_eq_abs]
  constructor <;> intro h <;> nlinarith

theorem of_single (hn : 5≤n) (hw : ‖w‖=1) (hd : Distinct w (2*n-2)) :
    Single (arc w n) := by
  refine ⟨AffineEquiv.refl _ _,w,hw,?_,?_⟩
  · rwa [hd.card (unit_ne hw) (by omega)]
  change (arc w n).image id=_
  rw [image_id,hd.card (unit_ne hw) (by omega)]

theorem of_paired (hn : 5≤n) (hw : ‖w‖=1) (hd : Distinct (w^2) (n-1)) :
    Paired (doubleArc w n) := by
  refine ⟨AffineEquiv.refl _ _,w,hw,?_,?_⟩
  · rwa [double_size hn hw hd]
  change (doubleArc w n).image id=_
  rw [image_id,double_size hn hw hd]
  rfl

end Turn.Shapes

end Directions
