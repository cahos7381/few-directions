module

public import Directions.Conic.WireRail

/-!
# Reconstructing the second point of a pencil throughout an interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}


namespace Pencil

def tangent (H : Coeff) (p : ℂ) : Quad ℝ := ⟨0,dy H p,dx H p⟩

def point (H : Coeff) (p : ℂ) (t : ℝ) : ℂ :=
  let X := (num H p).eval t/(den H).eval t
  ⟨X,p.im+t*(X-p.re)⟩

theorem point_re (hv : (den H).eval α ≠ 0) :
    ((point H p α).re-p.re)*(den H).eval α = -(tangent H p).eval α := by
  have he : (point H p α).re*(den H).eval α=(num H p).eval α :=
    div_mul_cancel₀ _ hv
  rw [sub_mul,he]
  simp only [num,den,tangent,Quad.eval]
  ring

theorem point_on (hp : eval p H=0) (hv : (den H).eval α≠0) :
    eval (point H p α) H=0 := by
  let z := point H p α
  have he : z.im=p.im+α*(z.re-p.re) := rfl
  have hr : (z.re-p.re)*(den H).eval α = -(tangent H p).eval α := point_re hv
  change quadValue _ _ _ _ _ _ z = 0
  change quadValue _ _ _ _ _ _ p = 0 at hp
  simp only [quadValue,he,den,tangent,Quad.eval,dx,dy] at hr hp ⊢
  linear_combination hp + (z.re-p.re)*hr

theorem point_dy (hv : (den H).eval α≠0) :
    dy H (point H p α) = (Pencil.vertical H p).eval α/(den H).eval α := by
  let z := point H p α
  have he : z.im=p.im+α*(z.re-p.re) := rfl
  have hr : (z.re-p.re)*(den H).eval α = -(tangent H p).eval α := point_re hv
  apply (eq_div_iff hv).mpr
  change dy H z*(den H).eval α=(Pencil.vertical H p).eval α
  simp only [he,den,tangent,Pencil.vertical,Quad.eval,dx,dy] at hr ⊢
  linear_combination (H 1+2*H 2*α)*hr

theorem point_slope (hv : (den H).eval α≠0) (ht : (tangent H p).eval α≠0) :
    (point H p α).re ≠ p.re ∧ slope p (point H p α)=α := by
  let z := point H p α
  have he : z.im=p.im+α*(z.re-p.re) := rfl
  have hr : (z.re-p.re)*(den H).eval α = -(tangent H p).eval α := point_re hv
  have hn : z.re≠p.re := by
    intro hh
    rw [hh,sub_self,zero_mul] at hr
    exact ht (neg_eq_zero.mp hr.symm)
  refine ⟨hn,?_⟩
  change slope p z=α
  rw [slope,chart_slope (show (z-p).re≠0 from sub_ne_zero.mpr hn),sub_im,sub_re,
    div_eq_iff (sub_ne_zero.mpr hn),he]
  ring

theorem point_at (hp : eval p H=0) (hx : eval x H=0) (he : x.re≠p.re)
    (hv : (den H).eval (slope p x)≠0) : point H p (slope p x)=x := by
  let z := point H p (slope p x)
  have hr : z.re=x.re := ((eq_div_iff hv).mpr (pencil_eq hp hx he).1).symm
  apply Complex.ext hr
  change p.im+slope p x*(z.re-p.re)=x.im
  rw [hr,slope,chart_slope (show (x-p).re≠0 from sub_ne_zero.mpr he),sub_im,sub_re,
    div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  ring

theorem point_continuous
    (h : ∀ t∈Set.Icc α β, (den H).eval t≠0) :
    ContinuousOn (fun t => (point H p t).re) (Set.Icc α β) := by
  change ContinuousOn ((num H p).eval/(den H).eval) _
  apply ContinuousOn.div _ _ h <;> unfold Quad.eval <;> fun_prop

end Pencil

end Wiring

end Directions
