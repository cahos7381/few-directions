module

public import Directions.Occupancy.SweepBranch
public import Directions.Occupancy.HullFive
public import Directions.Occupancy.Rigidity

/-!
# Two height functions for a conic, including the linear case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical
open Corners

variable {x y z p : ℂ} {q : Coeff} {A O : Finset ℂ}

namespace Equation

open Polynomial

def slopeY (q : Coeff) := C (q 1)*X+C (q 4)
def freeY (q : Coeff) := C (q 0)*X^2+C (q 3)*X+C (q 5)
def discr (q : Coeff) := (slopeY q)^2-C (4*q 2)*freeY q

theorem slope_degree (q : Coeff) : (slopeY q).natDegree ≤ 1 := by
  unfold slopeY
  refine deg_plus ((deg_times ?_ ?_).trans (by decide : 0+1 ≤ 1)) ?_ <;> simp

theorem free_degree (q : Coeff) : (freeY q).natDegree ≤ 2 := by
  unfold freeY
  refine deg_plus (deg_plus ((deg_times ?_ ?_).trans (by decide : 0+2 ≤ 2))
    ((deg_times ?_ ?_).trans (by decide : 0+1 ≤ 2))) ?_ <;> simp

theorem discr_degree (q : Coeff) : (discr q).natDegree ≤ 2 :=
  deg_minus (deg_sq (slope_degree q)) (deg_times (show (C (4*q 2)).natDegree ≤ 0 by rw [natDegree_C]) (free_degree q))

def up (q : Coeff) : Branch :=
  ⟨-slopeY q,discr q,C (2*q 2),by simpa using (slope_degree q).trans (by decide : 1 ≤ 2),
    discr_degree q,by rw [natDegree_C];decide⟩

def down (q : Coeff) : Branch :=
  ⟨slopeY q,discr q,C (-(2*q 2)),(slope_degree q).trans (by decide),
    discr_degree q,by rw [natDegree_C];decide⟩

def straight (q : Coeff) : Branch :=
  ⟨-freeY q,0,slopeY q,by simpa using free_degree q,by simp,slope_degree q⟩

theorem form (p : ℂ) (q : Coeff) :
    Corners.eval p q = q 2*p.im^2+(slopeY q).eval p.re*p.im+(freeY q).eval p.re := by
  change quadValue _ _ _ _ _ _ _ = _
  simp only [quadValue,slopeY,freeY,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem discriminant (p : ℂ) (q : Coeff) :
    (discr q).eval p.re = (2*q 2*p.im+(slopeY q).eval p.re)^2 - 4*q 2*Corners.eval p q := by
  rw [form,discr,eval_sub,eval_pow,eval_mul,eval_C]
  ring

def IsHit (f : Branch) (p : ℂ) := f.height p.re = Real.exp p.im

theorem both (hc : q 2 ≠ 0) (hp : Corners.eval p q = 0) :
    IsHit (up q) p ∨ IsHit (down q) p := by
  have hd := discriminant p q
  rw [hp,mul_zero,sub_zero] at hd
  have hv : 0 ≤ (discr q).eval p.re := hd.symm ▸ (sq_nonneg _)
  have hx := congrArg Real.sqrt hd
  rw [Real.sqrt_sq_eq_abs] at hx
  simp only [IsHit,Branch.hits,Branch.valid,Branch.value,up,down,eval_C,eval_neg]
  rcases le_total 0 (2*q 2*p.im+(slopeY q).eval p.re) with h|h
  · rw [abs_of_nonneg h] at hx
    exact Or.inl ⟨⟨hv,by positivity⟩,(div_eq_iff (by positivity)).mpr (by linarith)⟩
  rw [abs_of_nonpos h] at hx
  exact Or.inr ⟨⟨hv,by simp [hc]⟩,(div_eq_iff (by simp [hc])).mpr (by linarith)⟩

theorem real_hit (hc : q 2 ≠ 0) (hp : IsHit (up q) p ∨ IsHit (down q) p) :
    Corners.eval p q = 0 := by
  have he : (discr q).eval p.re = (2*q 2*p.im+(slopeY q).eval p.re)^2 := by
    simp only [IsHit,Branch.hits,Branch.valid,Branch.value,up,down,eval_C,eval_neg] at hp
    rcases hp with ⟨⟨hv,hn⟩,h⟩|⟨⟨hv,hn⟩,h⟩
    · have hm := (div_eq_iff hn).mp h
      rw [←Real.sq_sqrt hv,show Real.sqrt ((discr q).eval p.re) = 2*q 2*p.im+(slopeY q).eval p.re by
        linarith]
    have hm := (div_eq_iff hn).mp h
    rw [←Real.sq_sqrt hv,show Real.sqrt ((discr q).eval p.re) = -(2*q 2*p.im+(slopeY q).eval p.re) by
      linarith,neg_sq]
  exact (mul_eq_zero.mp (show 4*q 2*Corners.eval p q = 0 by linarith [discriminant p q])).resolve_left
    (by positivity)

end Equation

end Sweep

end Directions
