module

public import Addenda.Angles.AngleGridIncidence

/-!
# Two incidences per row suffice for a sharp base-two determinant bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}

theorem mixed_det (s : Finset (Fin n)) (hi : ∀ i∈s,band (A i))
    (ho : ∀ i∉s,edge (A i)) : |A.det|≤2^s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [card_empty,pow_zero]
    exact edge_det (fun i => ho i (notMem_empty i))
  | @insert i s his ih =>
    obtain ⟨x,y,hx,hy,he⟩ := hi i (mem_insert_self ..)
    have hb (v) (hv : edge v) : |(A.updateRow i v).det|≤2^s.card := by
      apply ih
      · intro j hj
        have hn : j≠ i := fun h => his (h ▸ hj)
        rw [updateRow_ne hn];exact hi _ (mem_insert_of_mem hj)
      intro j hj
      by_cases hn : j=i
      · rw [hn,updateRow_self];exact hv
      rw [updateRow_ne hn];exact ho _ (by simp [hn,hj])
    have ha := (abs_add_le ..).trans (add_le_add (hb _ hx) (hb _ hy))
    rwa [←det_updateRow_add,←he,updateRow_eq_self,←two_mul,←pow_succ',
      ←card_insert_of_notMem his] at ha

theorem band_det (h : ∀ i,band (A i)) : |A.det|≤2^n := by
  simpa using mixed_det univ (A:=A) (fun i _ => h i) (by simp)

theorem column_det (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (h : ∀ i,band (B i ∘ Fin.succ))
    (hb : ∀ i, |B i 0|≤1) : |B.det|≤((n:ℤ)+1)*2^n := by
  rw [det_succ_column_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (i : Fin (n+1)) :
      |(-1:ℤ)^i.val * B i 0 * (B.submatrix i.succAbove Fin.succ).det|≤2^n := by
    have hm := band_det (A:=B.submatrix i.succAbove Fin.succ) (fun j => h _)
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)).trans (by rwa [one_mul])
  exact (sum_le_sum (fun i _ => ht i)).trans_eq (by simp)

end AngleGrid

end Directions
