module

public import Directions.Reduction.LancetPermutation

/-!
# Polynomial interpolation of a full perturbed cubic Hankel determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

def matrixAt (P : Finset ℂ) (l : ℕ) (a : Fin l → Fin l → ℂ) (t : ℂ) :
    Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => a i j * ∑ x ∈ P,
    ((Vista.rays P).eval t)^2 / (jac P t x)^3 * (project t x)^(i.val+j.val)

theorem table_eval (hp : Regular P) (ht : t.im ≠ 0)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    (evalRingHom t).mapMatrix (table P l a Z) = matrixAt P l a t + Z := by
  ext i j
  change (C (a i j) * (quotient P 3 (i.val+j.val)).map ofRealHom + C (Z i j)).eval t =
    a i j * _ + Z i j
  rw [eval_add,eval_mul,eval_C,eval_C,cube_at hp ht]

theorem polynomial_det (hp : Regular P) (hn : 0 < P.card)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ F : ℂ[X], F.natDegree ≤ l*(l-1) + l*(2*(lines P).card+3-3*P.card) ∧
      ∀ t : ℂ, t.im ≠ 0 → F.eval t = (matrixAt P l a t + Z).det := by
  refine ⟨(table P l a Z).det,degree hp hn a Z,?_⟩
  intro t ht
  change (evalRingHom t) _ = _
  rw [RingHom.map_det,table_eval hp ht]

theorem short_zero (hp : Regular P) (h : 2*l+2*(lines P).card+1 < 3*P.card)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    table P l a Z = Z.map C := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [table,Matrix.of_apply,cube_zero hp (by omega)]
  simp

theorem nonzero_bound (hp : Regular P) (ht : t.im ≠ 0)
    {a : Fin l → Fin l → ℂ} {Z : Matrix (Fin l) (Fin l) ℂ}
    (hz : Z.rank < l) (he : (matrixAt P l a t + Z).det ≠ 0) :
    3*P.card ≤ 2*l+2*(lines P).card+1 := by
  by_contra! hn
  rw [← table_eval hp ht,short_zero hp hn] at he
  have hm : (evalRingHom t).mapMatrix (Z.map C) = Z := by
    ext i j
    exact eval_C
  rw [hm] at he
  have hr := Matrix.rank_of_det_ne_zero he
  rw [Fintype.card_fin] at hr
  omega

end Lancet

end Directions
