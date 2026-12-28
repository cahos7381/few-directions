module

public import Directions.Margin.JamisonRelations

/-!
# A nine-term relation for the distance on an affine circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Biquad

open scoped Classical Pointwise
variable {a b c d e f D k : ℂ} {i j h : ℕ} {S : Finset (ℂ × ℂ)}

abbrev Index := Fin 3 × Fin 3

def monomial (p : ℂ × ℂ) (t : Index) : ℂ :=
  p.1^(t.1.val) * p.2^(t.2.val)

def coeff (a b c d e f D : ℂ) (t : Index) : ℂ :=
  ![c,b,a] t.1 * ![f,e,d] t.2 - (if t = (1,1) then D else 0)

theorem coeff_origin (hc : c ≠ 0) (hf : f ≠ 0) :
    coeff a b c d e f D (0,0) ≠ 0 := by
  simp [coeff,hc,hf]

theorem coeff_sum (x y : ℂ) :
    (∑ t, coeff a b c d e f D t * monomial (x,y) t) =
      (a*x^2+b*x+c)*(d*y^2+e*y+f)-D*x*y := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,coeff,monomial]
  ring

theorem monomial_mem {p : ℂ × ℂ} (hh : 0 < h)
    (hx : p.1 ∈ roots h) (hy : p.2 ∈ roots h) (t : Index) :
    monomial p t ∈ roots h := by
  rw [mem_roots hh,monomial,mul_pow,pow_right_comm,pow_right_comm _ _ h,
    (mem_roots hh).mp hx,(mem_roots hh).mp hy,one_pow,one_pow,mul_one]

end Biquad

end Directions
