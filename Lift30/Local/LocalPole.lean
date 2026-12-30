/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalMobius
/-!
# Coordinates with a prescribed pole

The linear change below has determinant one. Under an arbitrary change of
frame the horizontal coordinate and all slope differences thus acquire
two common, nonzero factors.
-/

@[expose] public section
noncomputable section
open Function
open scoped Classical

namespace Directions.BandGap.Lift.Pole

open Projective
variable {E : Type} [NormedField E] {x y : E × E} {z : OnePoint E}

def flat (z : OnePoint E) (x : E × E) := cross x (vector z)

def vertical (z : OnePoint E) (x : E × E) :=
  if z = OnePoint.infty then x.2 else x.1

def grad (z : OnePoint E) (x : E × E) := vertical z x / flat z x

def corrected (z : OnePoint E) (t : E) (x : E × E) := vertical z x - flat z x*t

theorem flat_ne (hx : x ≠ 0) (he : project x ≠ z) : flat z x ≠ 0 := by
  intro hh
  apply he
  rw [project_ray (ray_of_cross hx (vector_ne z) hh),project_vector]

theorem flat_add (z : OnePoint E) (x y : E × E) : flat z (x+y) = flat z x + flat z y := by
  simp only [flat,cross,Prod.fst_add,Prod.snd_add]
  ring

theorem flat_sub (z : OnePoint E) (x y : E × E) : flat z (x-y) = flat z x - flat z y :=
  cross_sub ..

theorem flat_smul (z : OnePoint E) (a : E) (x : E × E) :
    flat z (a • x) = a*flat z x := cross_smul_left ..

theorem vertical_sub (z : OnePoint E) (x y : E × E) :
    vertical z (x-y) = vertical z x - vertical z y := by
  unfold vertical
  split <;> rfl

theorem vertical_smul (z : OnePoint E) (a : E) (x : E × E) :
    vertical z (a • x) = a*vertical z x := by
  unfold vertical
  split <;> rfl

theorem flat_det (z : OnePoint E) (x y : E × E) :
    flat z x*vertical z y - vertical z x*flat z y = cross x y := by
  unfold flat vertical vector
  split <;> simp only [cross] <;> ring

theorem grad_diff (hx : flat z x ≠ 0) (hy : flat z y ≠ 0) :
    (grad z x-grad z y)*(flat z x*flat z y) = -cross x y := by
  rw [←flat_det z,grad,grad]
  field_simp
  ring

theorem grad_ray (z : OnePoint E) (h : Ray x y) : grad z x = grad z y := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [grad,grad,flat_smul,vertical_smul,mul_div_mul_left _ _ ha]

theorem link {u : E × E} (h : Ray (x-y) u) (hu : flat z u ≠ 0) (t : E) :
    corrected z t x - corrected z t y =
      (flat z x-flat z y)*(grad z u-t) := by
  have hi : vertical z (x-y) = flat z (x-y)*grad z u := by
    obtain ⟨a,_,he⟩ := h
    rw [he,vertical_smul,flat_smul,grad,mul_assoc,mul_div_cancel₀ _ hu]
  rw [vertical_sub,flat_sub] at hi
  unfold corrected
  linear_combination hi

theorem coordinates (z : OnePoint E) (t : E) :
    ∃ a b c d : E, ∀ x : E × E, x =
      (a*flat z x+b*corrected z t x,c*flat z x+d*corrected z t x) := by
  by_cases hz : z = OnePoint.infty
  · subst z
    exact ⟨1,0,t,1,fun x => by
      ext <;> simp [corrected,vertical,flat,cross,vector_infty];ring⟩
  exact ⟨t,1,t*unpoint z-1,unpoint z,fun x => by
    ext <;> simp only [corrected,flat,vector,vertical,ite_eq_right hz,cross] <;> ring⟩

theorem covariance (m : Projective.Matrix E) (z : OnePoint E) :
    ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x, flat (mobius m z) (act m x) = a*flat z x) ∧
      ∀ x y, flat z x ≠ 0 → flat z y ≠ 0 →
        grad (mobius m z) (act m x) - grad (mobius m z) (act m y) =
          b*(grad z x-grad z y) := by
  have hv : Ray (vector (mobius m z)) (act m (vector z)) :=
    (vector_project ((act_ne m _).mpr (vector_ne z))).symm
  obtain ⟨k,hk,hv⟩ := hv
  let a := k*determinant m
  have ha : a ≠ 0 := mul_ne_zero hk (determinant_ne m)
  have he (x : E × E) : flat (mobius m z) (act m x) = a*flat z x := by
    unfold flat a
    rw [hv,cross_smul_right,cross_act,mul_assoc]
  refine ⟨a,determinant m/(a*a),ha,div_ne_zero (determinant_ne m) (mul_ne_zero ha ha),he,?_⟩
  intro x y hx hy
  have hx' := (he x).trans_ne (mul_ne_zero ha hx)
  have hy' := (he y).trans_ne (mul_ne_zero ha hy)
  apply mul_right_cancel₀ (mul_ne_zero hx' hy')
  rw [grad_diff hx' hy',cross_act,he,he]
  calc
    _ = determinant m * ((grad z x-grad z y)*(flat z x*flat z y)) := by
      rw [grad_diff hx hy,mul_neg]
    _ = _ := by field_simp

end Directions.BandGap.Lift.Pole
