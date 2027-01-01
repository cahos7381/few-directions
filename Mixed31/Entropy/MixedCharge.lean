/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Explicit constants for the two loss estimates in the certificate.
The estimates allow both d and r to vanish. -/

open Real
open Label (Grid mono unit corner)
variable {d r b C L e m : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ}

def charge (d r b C L : ℕ) := r*b*(C+2*(d+1)+2)*(L+1)+2*r+1

theorem charge_pos (d r b C L : ℕ) : (0:ℝ)<charge d r b C L := by
  exact_mod_cast (show 0<charge d r b C L by unfold charge;omega)

theorem charge_change (d r b C L e : ℕ) :
    2*(r:ℝ)*e ≤ (charge d r b C L:ℝ)*e := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2*r≤charge d r b C L by unfold charge;omega)

theorem charge_deficit (d r b C L e : ℕ) (hm : 0<m) (A : Finset ℂ) :
    (r:ℝ)*((m:ℝ)*b*((C+2*((d+1)*m)+2*m:ℕ):ℝ)*(((L+1)*e:ℕ):ℝ)) ≤
      (charge d r b C L:ℝ)*((A.card:ℝ)+(m:ℝ)^2*e) := by
  have hb : C+2*((d+1)*m)+2*m ≤ (C+2*(d+1)+2)*m := by
    have hc : C≤C*m := by simpa using Nat.mul_le_mul_left C hm
    rw [add_mul _ 2,add_mul C,mul_assoc 2]
    omega
  have hh : r*b*(C+2*(d+1)+2)*(L+1) ≤ charge d r b C L := by unfold charge;omega
  have hu : r*(m*b*(C+2*((d+1)*m)+2*m)*((L+1)*e)) ≤
      charge d r b C L*(A.card+m^2*e) := by
    calc
      _ ≤ r*(m*b*((C+2*(d+1)+2)*m)*((L+1)*e)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))
      _ = r*b*(C+2*(d+1)+2)*(L+1)*(m^2*e) := by ring
      _ ≤ _ := Nat.mul_le_mul hh (Nat.le_add_left _ _)
  exact_mod_cast hu

namespace LatticeFrame

variable (h : LatticeFrame B b q v A C L e)

include h in
theorem local_deficit (hb : 2≤b) (hm : 0<m) (n : Grid (d+1)) :
    (∑ x∈A, max ((m:ℝ)*(r*log b)-info b m q v A (n-corner m n) x) 0) ≤
      (charge d r b C L:ℝ)*((A.card:ℝ)+(m:ℝ)^2*e) := by
  have hu (j : Fin r) := block_deficit hb
    (mul_ne_zero (mono_nonzero hb h.independent _) (h.vectors.ne_zero j))
    (h.translated hm n j) h.integer_action m
  have he : (m:ℝ)*(r*log b)=∑ _j : Fin r, (m:ℝ)*log b := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [he,info,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => positive_sum _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => hu j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact charge_deficit d r b C L e hm A

end LatticeFrame

end Directions.Critical.ComplexGap.Mixed
