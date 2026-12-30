module

public import Addenda.Asymptotics.SlopeCopyTrace

/-!
# All oriented triples have the same sign
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


theorem slope_product (hne : x.re≠y.re) :
    (y.re-x.re)*Directions.slope x y=y.im-x.im := by
  rw [Directions.slope,chart_slope (by rw [sub_re];exact sub_ne_zero.mpr hne.symm),
    sub_im,sub_re,mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm)]

theorem area_read (hxy : x.re≠y.re) (hxz : x.re≠z.re) :
    turn x y z=(y.re-x.re)*(z.re-x.re)*(Directions.slope x z-Directions.slope x y) := by
  simp only [turn,det,sub_re,sub_im]
  linear_combination (z.re-x.re)*slope_product hxy - (y.re-x.re)*slope_product hxz

variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Trace P G D)
include o

theorem Trace.area (hx : x∈P) (hy : y∈P) (hz : z∈P) :
    0<turn (G x) (G y) (G z) ↔ 0<turn x y z := by
  by_cases hxy : x=y
  · subst y;simp [turn,det]
  by_cases hxz : x=z
  · subst z;simp [turn,det]
  have ha (x) (hx : x∈P) (y) (hy : y∈P) : (G x).re<(G y).re ↔ x.re<y.re :=
    (o.left x hx y hy).symm
  rw [area_read (o.sep hx hy hxy) (o.sep hx hz hxz),
    area_read (o.old.re_ne hx hy hxy) (o.old.re_ne hx hz hxz)]
  simp only [mul_pos_iff,mul_neg_iff,sub_pos,sub_neg,ha _ hx _ hy,ha _ hy _ hx,
    ha _ hx _ hz,ha _ hz _ hx,o.slope_lt hx hy hxy hx hz hxz,o.slope_lt hx hz hxz hx hy hxy]

end Turn.Copy

end Directions
