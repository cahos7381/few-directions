module

public import Directions.Rigidity.Trace27EntropyGrid
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A smooth field extracting the logarithm of the gradient by divergence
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

def side (ε y : ℝ) := Real.sqrt (y^2+ε^2)
def logSize (ε x y : ℝ) := Real.log (x^2+y^2+ε^2) / 2
def fieldCore (x y : ℝ) := x * (Real.log (x^2+y^2)/2) + y * Real.arctan (x/y)
def field (ε x y : ℝ) := fieldCore x (side ε y)
def cross (ε x y : ℝ) := y / side ε y * Real.arctan (x / side ε y)

theorem side_pos (hε : 0 < ε) (y : ℝ) : 0 < side ε y := by
  unfold side
  positivity

theorem side_square (ε y : ℝ) : side ε y ^ 2 = y^2+ε^2 := by
  exact Real.sq_sqrt (by positivity)

theorem field_formula (ε x y : ℝ) :
    field ε x y = x*logSize ε x y + side ε y * Real.arctan (x/side ε y) := by
  rw [field,fieldCore,side_square,← add_assoc]
  rfl

theorem logSize_swap (ε x y : ℝ) : logSize ε x y = logSize ε y x := by
  rw [logSize,logSize,add_comm (x^2)]

theorem field_c1 (hε : 0 < ε) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun z => field ε (f z) (g z)) := by
  have hs : ContDiff ℝ 1 (fun z => side ε (g z)) :=
    ((hg.pow 2).add contDiff_const).sqrt (fun _ => by positivity)
  have hn : ∀ z,side ε (g z) ≠ 0 := fun _ => (side_pos hε _).ne'
  have hp : ∀ z, f z ^ 2 + side ε (g z) ^ 2 ≠ 0 := fun z => by
    have := side_pos hε (g z)
    positivity
  exact (hf.mul ((((hf.pow 2).add (hs.pow 2)).log hp).div_const 2)).add
    (hs.mul (Real.contDiff_arctan.comp (hf.div hs hn)))

theorem fieldCore_identity (x p q : ℝ) (hy : 0 < y) :
    x * (((2*x*p + 2*y*q)/(x^2+y^2))/2) +
    y * (1/(1+(x/y)^2)*((p*y-x*q)/y^2)) = p := by
  rw [div_pow,add_div' _ _ _ (pow_ne_zero 2 hy.ne'),one_mul]
  have h : 0 < x^2+y^2 := by positivity
  have k : 0 < y^2+x^2 := by positivity
  field_simp
  ring

theorem fieldCore_deriv {a b : ℝ → ℝ} (ha : HasDerivAt a p t) (hb : HasDerivAt b q t)
    (hk : 0 < b t) :
    HasDerivAt (fun t => fieldCore (a t) (b t))
      ((1 + Real.log (a t ^ 2 + b t ^ 2)/2)*p + Real.arctan (a t / b t)*q) t := by
  have hp : a t ^ 2 + b t ^ 2 ≠ 0 := by positivity
  have hd := (ha.mul ((((ha.pow 2).add (hb.pow 2)).log hp).div_const 2)).add
    (hb.mul (ha.div hb hk.ne').arctan)
  simp only [Pi.add_apply,Pi.div_apply,Pi.pow_apply,show (2:ℕ)-1 = 1 by rfl,pow_one,
    Nat.cast_ofNat] at hd
  convert hd using 1 <;> try rfl
  linarith only [fieldCore_identity (a t) p q hk]

theorem side_deriv {b : ℝ → ℝ} (hb : HasDerivAt b q t) (hε : 0 < ε) :
    HasDerivAt (fun x => side ε (b x)) (b t / side ε (b t) * q) t := by
  have hp : b t ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hd := ((hb.pow 2).add_const (ε^2)).sqrt hp
  simp only [Pi.pow_apply,show (2:ℕ)-1 = 1 by rfl,pow_one,Nat.cast_ofNat] at hd
  convert hd using 1 <;> try rfl
  unfold side
  ring

theorem field_deriv {a b : ℝ → ℝ} (ha : HasDerivAt a p t) (hb : HasDerivAt b q t)
    (hε : 0 < ε) :
    HasDerivAt (fun t => field ε (a t) (b t))
      ((1+logSize ε (a t) (b t))*p + cross ε (a t) (b t)*q) t := by
  have hd := fieldCore_deriv ha (side_deriv hb hε) (side_pos hε (b t))
  rw [side_square,← add_assoc] at hd
  convert hd using 1 <;> try rfl
  unfold logSize cross
  ring

end Wolff
end Directions
