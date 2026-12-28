module

public import Directions.Rigidity.Trace27EntropyField

/-!
# Divergence of the regularized vector field composed with the gradient
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

open Real

variable {ε p q : ℝ}

def fieldX (ε : ℝ) (u : ℂ → ℝ) (z : ℂ) := field ε (dx u z) (dy u z)
def fieldY (ε : ℝ) (u : ℂ → ℝ) (z : ℂ) := field ε (dy u z) (dx u z)
def mixedTerm (ε : ℝ) (u : ℂ → ℝ) (z : ℂ) :=
  (cross ε (dx u z) (dy u z) + cross ε (dy u z) (dx u z)) * dy (dx u) z
def density (ε : ℝ) (u : ℂ → ℝ) (z : ℂ) :=
  logSize ε (dx u z) (dy u z) * lap u z

theorem fieldX_c1 (hu : ContDiff ℝ 2 u) (hε : 0 < ε) : ContDiff ℝ 1 (fieldX ε u) :=
  field_c1 hε (partial_c1 hu 1) (partial_c1 hu I)

theorem fieldY_c1 (hu : ContDiff ℝ 2 u) (hε : 0 < ε) : ContDiff ℝ 1 (fieldY ε u) :=
  field_c1 hε (partial_c1 hu I) (partial_c1 hu 1)

theorem field_partial (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hε : 0 < ε)
    (z v : ℂ) :
    partialAlong (fun x => field ε (f x) (g x)) v z =
      (1+logSize ε (f z) (g z))*partialAlong f v z +
        cross ε (f z) (g z) * partialAlong g v z := by
  have ha := deriv_ray (hf.differentiable one_ne_zero) z v 0
  have hb := deriv_ray (hg.differentiable one_ne_zero) z v 0
  have hc := deriv_ray ((field_c1 hε hf hg).differentiable one_ne_zero) z v 0
  simpa only [ofReal_zero,mul_zero,add_zero] using hc.unique (field_deriv ha hb hε)

theorem div_field (hu : ContDiff ℝ 2 u) (hε : 0 < ε) (z : ℂ) :
    dx (fieldX ε u) z + dy (fieldY ε u) z =
      density ε u z + lap u z + mixedTerm ε u z := by
  have hx : dx (fieldX ε u) z =
      (1+logSize ε (dx u z) (dy u z))*dx (dx u) z + cross ε (dx u z) (dy u z)*dx (dy u) z :=
    field_partial (partial_c1 hu 1) (partial_c1 hu I) hε z 1
  have hy : dy (fieldY ε u) z =
      (1+logSize ε (dy u z) (dx u z))*dy (dy u) z + cross ε (dy u z) (dx u z)*dy (dx u) z :=
    field_partial (partial_c1 hu I) (partial_c1 hu 1) hε z I
  rw [hx,hy,← mixed_commute hu z,logSize_swap ε (dy u z),density,lap,mixedTerm]
  ring

end Wolff
end Directions
