module

public import Directions.Margin.MannMinor

/-!
# The cofactor expansion inherits every relation between the columns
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

variable [Fintype α] {c : α → ℂ}

theorem det_sum (d : α)
    (hz : ∀ v ∈ S, ∑ e, c e * F v e = 0) (hr : ∀ j, R j∈S) (hi : i ∈ S) :
    ∑ e, c e * (frame F (head i R) (head e J)).det = 0 := by
  let A := frame F (head i R) (head d J)
  have h (e : α) : (frame F (head i R) (head e J)).det =
      ∑ j : Fin (n+1), F (head i R j) e *
        ((-1:ℂ) ^ (j:ℕ) * (A.submatrix Fin.succ j.succAbove).det) := by
    rw [det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    have he : (frame F (head i R) (head e J)).submatrix Fin.succ j.succAbove =
        A.submatrix Fin.succ j.succAbove := by
      ext s t
      simp only [A,submatrix_apply,frame,of_apply,head_succ]
    rw [he]
    simp only [frame,of_apply,head_zero]
    ring
  simp only [h,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [←mul_assoc,←sum_mul,hz _ (head_mem hi hr j),zero_mul]

theorem zero (hz : ∀ v ∈ S, ∑ e, c e * F v e = 0) (hd : c d ≠ 0)
    (hr : ∀ j, R j∈S) (hj : ∀ j, J j≠d)
    (hm : ¬minor F S d (n+1)) (hi : i ∈ S) :
    (frame F (head i R) (head d J)).det = 0 := by
  have h := det_sum (J:=J) d hz hr hi
  rw [sum_eq_single_of_mem d (mem_univ _)] at h
  · exact (mul_eq_zero.mp h).resolve_left hd
  intro e _ he
  have hs : (frame F (head i R) (head e J)).det = 0 :=
    by_contra fun hn => hm ⟨_,_,head_mem hi hr,head_avoid he hj,hn⟩
  rw [hs,mul_zero]

end Mann

end Directions
