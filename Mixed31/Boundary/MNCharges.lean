/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNWords
public import Mixed31.Boundary.MNDeficit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! One constant controls transport and local loss for every lattice
of measured exponents and every positive block length. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

def charge (d H C L r D : ℕ) (R σ : ℝ) : ℝ :=
  1+2*(D:ℝ)*r+r*(R+D)+2*r*σ*D*moveCost d H C L

theorem charge_pos (d H C L r D : ℕ) (hR : 0≤R) (hs : 0<σ) :
    0<charge d H C L r D R σ := by unfold charge;positivity

theorem charge_change (d H C L r D e : ℕ) (hR : 0≤R) (hs : 0<σ) :
    2*(D:ℝ)*r*e ≤ charge d H C L r D R σ*e := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold charge
  exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem charge_loss (d H C L r D e m : ℕ) (A : Finset ℂ) (hR : 0≤R) (hs : 0<σ) :
    (r:ℝ)*((R+D)*A.card+2*(m*σ)*D*((moveCost d H C L*m*e:ℕ):ℝ)) ≤
      charge d H C L r D R σ*((A.card:ℝ)+(m:ℝ)^2*e) := by
  have ha : (r:ℝ)*(R+D) ≤ charge d H C L r D R σ := by
    unfold charge
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hb : 2*(r:ℝ)*σ*D*moveCost d H C L ≤ charge d H C L r D R σ :=
    le_add_of_nonneg_left (by positivity)
  rw [mul_add (charge ..)]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity)))
  push_cast
  ring

namespace LatticeFrame

variable (h : LatticeFrame B K u q v A C L e)

include h in
theorem local_deficit (hT : Cover K u ρ D c m (digits H u m)) (hu : u≠0)
    (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R)
    (hm : 0<m) (n : Grid (d+1)) :
    (∑ x∈A, max ((m:ℝ)*(r*σ)-score hT.S u m q v A (n-corner m n) x) 0) ≤
      charge d H C L r D R σ*((A.card:ℝ)+(m:ℝ)^2*e) := by
  have hv (j : Fin r) := gain_deficit hT
    (mul_ne_zero (mono_nonzero hu h.independent _) (h.vectors.ne_zero j))
    hs hR hr (h.shifts hm n j H)
  have he : (m:ℝ)*(r*σ)=∑ _j : Fin r, (m:ℝ)*σ := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [he,score,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => positive_sum _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => hv j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact charge_loss d H C L r D e m A hR hs

end LatticeFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
