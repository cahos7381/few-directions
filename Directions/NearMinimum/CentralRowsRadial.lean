module

public import Directions.NearMinimum.CentralRowsModel

/-!
# Directions through the center as products of antipodes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Chart
variable (c : Chart X G)
include c

theorem chord (hx : x ∈ X) (hy : y ∈ X) (hne : y ≠ x) :
    c.dir (fan y x) = c.point x * c.point y :=
  c.prod x (in_joint hx) y (in_joint hy) hne.symm

theorem distinct (hx : x ∈ X) (hy : y ∈ X) : -x ≠ y :=
  fun h => c.free _ hx (h.symm ▸ hy)

theorem radial (hx : x ∈ X) : c.dir (fan 0 x) = c.point (-x) * c.point x := by
  rw [←c.prod _ (neg_joint hx) _ (in_joint hx) (c.distinct hx hx),fan,sub_zero,
    show -x-x=-(2:ℝ) • x by rw [neg_smul,two_smul];abel,code_smul _ (by norm_num)]

theorem axis (hx : x ∈ X) : c.dir (fan x 0) = c.point (-x) * c.point x := by
  rw [←c.radial hx,fan,fan,code_sub_swap]

theorem cross (hx : x ∈ X) (hy : y ∈ X) :
    c.point (-x) * c.point y = c.point x * c.point (-y) := by
  rw [← c.prod _ (neg_joint hx) _ (in_joint hy) (c.distinct hx hy),
    ← c.prod _ (in_joint hx) _ (neg_joint hy) (c.distinct hy hx).symm,
    show -x-y=-(x- -y) by abel,code_neg]

theorem ratio (hx : x ∈ X) (hy : y ∈ X) :
    c.point (-x) / c.point (-y) = c.point x / c.point y :=
  div_eq_div_iff_mul_eq_mul.mpr (c.cross hx hy)

theorem gap (hx : x ∈ X) (hy : y ∈ X) : c.point (-x) ≠ c.point y :=
  fun h => c.distinct hx hy (c.inj (neg_joint hx) (in_joint hy) h)

end Chart

end CompleteViews

end Directions
