module

public import Directions.Margin.Rank28Restricted
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# An explicit unit vector and its antiderivative on the unit interval
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Complex

def abscissa (t : ℝ) : ℝ := 2*t-1
def height (t : ℝ) : ℝ := Real.sqrt (1-abscissa t ^ 2)

def primitive (t : ℝ) : ℂ :=
  ((abscissa t ^ 3/3 - abscissa t/2 : ℝ) : ℂ) + ((height t ^ 3/3 : ℝ) : ℂ) * I

def raw (t : ℝ) : ℂ :=
  ((2 * abscissa t ^ 2 - 1 : ℝ) : ℂ) + ((-2 * abscissa t * height t : ℝ) : ℂ) * I

def vector (t : ℝ) : ℂ := raw (max 0 (min t 1))

variable {t : ℝ}

theorem height_sq (ht : t ∈ Icc (0:ℝ) 1) : height t ^ 2 = 1-abscissa t ^ 2 := by
  apply Real.sq_sqrt
  unfold abscissa
  nlinarith [ht.1,ht.2]

theorem vector_eq (ht : t ∈ Icc (0:ℝ) 1) : vector t = raw t := by
  rw [vector,min_eq_left ht.2,max_eq_right ht.1]

theorem vector_cont : Continuous vector := by
  unfold vector raw height abscissa
  fun_prop

theorem primitive_cont : Continuous primitive := by
  unfold primitive height abscissa
  fun_prop

theorem vector_norm (t : ℝ) : ‖vector t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,vector]
  generalize hx : max 0 (min t 1) = u
  have hu : u ∈ Icc (0:ℝ) 1 := by
    rw [← hx]
    exact ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  rw [Complex.normSq_apply]
  simp only [raw,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
  linear_combination 4 * abscissa u ^ 2 * height_sq hu

theorem as_complex {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x => (f x : ℂ)) (f' : ℂ) t :=
  ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

end Directions.Rank28
