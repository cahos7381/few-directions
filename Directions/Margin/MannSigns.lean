module

public import Directions.Margin.MannExpansion

/-!
# Determinant terms and the nonzero subsum at the distinguished column
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

open Matrix
variable {F : ι → α → ℂ} {R : Fin n → ι} {J : Fin n → α} {d e : α} {i : ι}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))

def sign (σ : Perm n) : ℚ := (Equiv.Perm.sign σ : ℤ)

def rest (F : ι → α → ℂ) (R : Fin n → ι) (J : Fin (n+1) → α) (σ : Perm n) :=
  ∏ j : Fin n, F (R j) (J (σ j.succ))

def tile (F : ι → α → ℂ) (R : Fin n → ι) (J : Fin (n+1) → α) (g : α → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (fun a b => head (g (J a)) (fun j => F (R j) (J a)) b)

theorem terms (F : ι → α → ℂ) (R : Fin n → ι) (J : Fin (n+1) → α) (g : α → ℂ) :
    (tile F R J g).det = ∑ σ : Perm n, (sign σ:ℂ) * (g (J (σ 0)) * rest F R J σ) := by
  rw [det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [tile,of_apply,head_zero,head_succ,rest,sign,Rat.cast_intCast]

theorem original (F : ι → α → ℂ) (R : Fin n → ι) (J : Fin (n+1) → α) (i : ι) :
    (frame F (head i R) J).det =
      ∑ σ : Perm n, (sign σ:ℂ)* (F i (J (σ 0)) * rest F R J σ) := by
  rw [←terms]
  congr 1
  ext a b
  cases b using Fin.cases <;> simp only [frame,of_apply,tile,head_succ,head_zero]

theorem pivotal (F : ι → α → ℂ) (R : Fin n → ι) (hj : ∀ j, J j≠d) (g : α → ℂ) :
    (∑ σ : Perm n with head d J (σ 0) = d,
      (sign σ:ℂ) * (g (head d J (σ 0)) * rest F R (head d J) σ)) =
      g d * (frame F R J).det := by
  let w := fun a => if a=d then g a else 0
  let B := tile F R (head d J) w
  have he : B.submatrix (0 : Fin (n+1)).succAbove Fin.succ = frame F R J := by
    ext i j
    simp only [B,Fin.succAbove_zero,submatrix_apply,tile,frame,of_apply,head_succ]
  calc
    _ = B.det := by
      rw [sum_filter,show B=_ from rfl,terms]
      refine sum_congr rfl fun σ _ => ?_
      unfold w
      split <;> simp
    _ = _ := by
      rw [det_succ_column_zero,sum_eq_single_of_mem 0 (mem_univ _)]
      · rw [he]
        simp [B,tile,head_zero,w]
      intro j _ hne
      cases j using Fin.cases with
      | zero => exact False.elim (hne rfl)
      | succ i => simp [B,tile,head_zero,head_succ,w,hj]

end Mann

end Directions
