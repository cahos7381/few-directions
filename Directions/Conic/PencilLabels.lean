module

public import Directions.Conic.PencilShape
public import Directions.Occupancy.LookShape

/-!
# Real slopes and the graph associated to a triangle with one observation direction
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

abbrev Labels := ℝ × ℝ × ℝ × ℝ

def ratio (u v w e : ℝ) : ℝ := (v-w)*(u-e)/(u-v)

def graph (q : Labels) : Curve :=
  let z := ratio q.1 q.2.1 q.2.2.1 q.2.2.2
  ⟨q.2.2.1+z,q.2.2.2-z,-q.2.2.2*q.2.2.1⟩

def Valid (q : Labels) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
  q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.2

theorem valid_graph (h : Valid (u,v,w,e)) : (graph (u,v,w,e)).Good := by
  obtain ⟨huv,huw,hvw,hue,hve⟩ :
    u≠v ∧ u≠w ∧ v≠w ∧ u≠e ∧ v≠e := h
  have hn : ratio u v w e ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hvw) (sub_ne_zero.mpr hue))
      (sub_ne_zero.mpr huv)
  have hh : e-w-ratio u v w e = (e-v)*(u-w)/(u-v) := by
    unfold ratio
    field_simp
    ring
  change (w+ratio u v w e)*(e-ratio u v w e)+ -e*w ≠ 0
  rw [show (w+ratio u v w e)*(e-ratio u v w e)+ -e*w =
    ratio u v w e*(e-w-ratio u v w e) by ring,hh]
  exact mul_ne_zero hn (div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hve.symm) (sub_ne_zero.mpr huw)) (sub_ne_zero.mpr huv))

theorem hit_w : (graph (u,v,w,e)).Hit (w,w) := by
  simp only [graph,Curve.Hit]
  ring

theorem hit_e : (graph (u,v,w,e)).Hit (e,e) := by
  simp only [graph,Curve.Hit]
  ring

theorem hit_uv (h : u≠v) : (graph (u,v,w,e)).Hit (u,v) := by
  simp only [graph,Curve.Hit,ratio]
  field_simp
  ring

theorem hit_iff (h : u≠v) :
    (graph (u,v,w,e)).Hit (f,g) ↔
    (u-v)*(f-e)*(g-w)=(v-w)*(u-e)*(f-g) := by
  simp only [graph,Curve.Hit,ratio]
  field_simp
  constructor
  · intro he
    linear_combination he
  · intro he
    linear_combination he

theorem cross_product {x y z : ℝ} (huv : u≠v) (hx : x≠0)
    (h₁ : (v-w)*y=(u-w)*x) (h₂ : (e-f)*z=(u-f)*x)
    (h₃ : (e-g)*z=(v-g)*y) : (graph (u,v,w,e)).Hit (f,g) := by
  apply (hit_iff huv).mpr
  apply mul_left_cancel₀ hx
  linear_combination -(v-g)*(e-f)*h₁ + (v-w)*(e-g)*h₂ - (v-w)*(e-f)*h₃

variable {a b c p : ℂ}

theorem meet_ends (ha : a.re≠b.re) (hb : a.re≠c.re) (hc : b.re≠c.re) :
    (slope a c-slope b c)*(c.re-a.re)=(slope a b-slope b c)*(b.re-a.re) := by
  linear_combination Views.diff_slope ha - Views.diff_slope hb + Views.diff_slope hc

theorem physical_hit (hab : a.re≠b.re) (hac : a.re≠c.re) (hbc : b.re≠c.re)
    (hap : a.re≠p.re) (hbp : b.re≠p.re) (hcp : c.re≠p.re)
    (huv : slope a b≠slope a c) :
    (graph (slope a b,slope a c,slope b c,slope a p)).Hit (slope b p,slope c p) :=
  cross_product huv (sub_ne_zero.mpr hab.symm) (meet_ends hab hac hbc)
    (meet_ends hab hap hbp) (meet_ends hac hap hcp)

end Directions.ViewPencils
