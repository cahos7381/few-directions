module

public import Directions.Conic.PencilGrid

/-!
# A fractional graph determined by three samples
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

structure Curve where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Curve

def Hit (C : Curve) (p : Pt) := p.2 * (p.1-C.b) = C.a*p.1+C.c

def Good (C : Curve) := C.a*C.b+C.c ≠ 0

variable {C J : Curve} {p q r : Pt}

theorem avoid (hc : C.Good) (hp : C.Hit p) : p.1 - C.b ≠ 0 := by
  intro he
  rw [Hit,he,mul_zero,sub_eq_zero.mp he] at hp
  exact hc hp.symm

theorem single (hc : C.Good) (hp : C.Hit p) (hq : C.Hit q) (he : p.1=q.1) :
    p=q := by
  refine Prod.ext he (mul_right_cancel₀ (avoid hc hp) ?_)
  rw [hp,he,hq]

theorem ordered (hc : C.Good) : Orderable C.Hit := by
  refine orderable_of_quadratic (u:=⟨0,C.a,C.c⟩) (v:=⟨0,1,-C.b⟩) ?_
  intro p hp
  simpa [Grid.QuadraticSample,Quad.eval,sub_eq_add_neg,Hit] using
    (show p.1-C.b ≠ 0 ∧ C.Hit p from ⟨avoid hc hp,hp⟩)

theorem coeffs {a b c : ℝ} (h₁ : a*u^2+b*u+c = 0) (h₂ : a*v^2+b*v+c = 0)
    (h₃ : a*w^2+b*w+c = 0) (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    a=0 ∧ b=0 ∧ c=0 := by
  have he₁ : a*(u+v)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination h₁ - h₂
  have he₂ : a*(u+w)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huw)
    linear_combination h₁ - h₃
  have ha : a=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hvw)
    linear_combination he₁ - he₂
  rw [ha,zero_mul,zero_add] at he₁
  exact ⟨ha,he₁,by simpa [ha,he₁] using h₁⟩

theorem eliminate (hp : C.Hit p) (hq : J.Hit p) :
    (C.a-J.a)*p.1^2+(C.c-J.c+C.b*J.a-C.a*J.b)*p.1+(C.b*J.c-J.b*C.c)=0 := by
  unfold Hit at hp hq
  linear_combination (p.1-C.b)*hq - (p.1-J.b)*hp

theorem unique (hc : C.Good) (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hp : C.Hit p) (hq : C.Hit q) (hr : C.Hit r)
    (hp' : J.Hit p) (hq' : J.Hit q) (hr' : J.Hit r) : C=J := by
  obtain ⟨ha,hb,hd⟩ := coeffs (eliminate hp hp') (eliminate hq hq') (eliminate hr hr')
    (fun e => hpq (single hc hp hq e)) (fun e => hpr (single hc hp hr e))
    (fun e => hqr (single hc hq hr e))
  have hae := sub_eq_zero.mp ha
  rw [←hae] at hb
  have hbe : C.b=J.b := by
    apply mul_left_cancel₀ (show C.a*C.b+C.c ≠ 0 from hc)
    linear_combination C.b*hb + hd
  rw [←hbe,mul_comm C.b C.a,add_sub_cancel_right] at hb
  have hce := sub_eq_zero.mp hb
  cases C
  cases J
  simp_all

theorem fixed_bound (D : Finset ℝ) (C : Curve) : (D.filter fun x => C.Hit (x,x)).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp h
  have he : ∀ x, C.Hit (x,x) → 1*x^2+(-(C.b+C.a))*x+(-C.c)=0 := by
    intro x hx
    change x*(x-C.b)=C.a*x+C.c at hx
    linear_combination hx
  obtain ⟨h1,-⟩ := coeffs (he u (mem_filter.mp hu).2) (he v (mem_filter.mp hv).2)
    (he w (mem_filter.mp hw).2) huv huw hvw
  exact one_ne_zero h1

end Curve

end Directions.ViewPencils
