module

public import Directions.NearMinimum.LowRowsTrace

/-!
# The trace identity cannot hold through two successive cubings
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

def cubeTrace (t u : ℂ) := t^3+u*(3-3*(t*conj t))

theorem vertex_cube (h : Charted X A V W) (j : ℕ) :
    powerSum V (3*j)=cubeTrace (powerSum V j) (mass V^j) := by
  have he := newton_three h.three j
  unfold cubeTrace newtonThree at *
  linear_combination he/2-3*powerSum V j*h.pair j

theorem norm_step {t u : ℂ} (hu : u*conj u=1) (ht : invariant t u) :
    let r := t*conj t
    let y := cubeTrace t u
    y*conj y=9-2*r*(r-3)^2 ∧
      y*conj u+conj y*u=r^2+6-6*r := by
  unfold invariant at ht
  dsimp only [cubeTrace]
  simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,starRingEnd_self_apply]
  constructor
  · linear_combination (3-3*(t*conj t))^2*hu - (3-3*(t*conj t))*ht
  linear_combination 2*(3-3*(t*conj t))*hu - ht

theorem square_test {t u : ℂ} (hu : u*conj u=1) (ht : invariant t (u^3)) :
    (t*conj t)^2 = (t*conj u+conj t*u)^3-3*(t*conj t)*(t*conj u+conj t*u) := by
  unfold invariant at ht
  rw [map_pow] at ht
  linear_combination ht-3*(t*conj t)*(t*conj u+conj t*u)*hu

theorem step_three {t u : ℂ} (hu : u*conj u=1) (ht : invariant t u)
    (ht' : invariant (cubeTrace t u) (u^3)) :
    cubeTrace t u*conj (cubeTrace t u)=3 := by
  obtain ⟨ha,hb⟩ := norm_step hu ht
  have he := square_test hu ht'
  rw [ha,hb] at he
  have hz : (9-2*(t*conj t)*(t*conj t-3)^2-3)^2=0 := by linear_combination 4*he/3
  exact ha.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem no_two_steps {t u : ℂ} (hu : u*conj u=1) (ht : invariant t u)
    (h₁ : invariant (cubeTrace t u) (u^3))
    (h₂ : invariant (cubeTrace (cubeTrace t u) (u^3)) ((u^3)^3)) : False := by
  have hu' : u^3*conj (u^3)=1 := by rw [map_pow,←mul_pow,hu,one_pow]
  have h₃ := (norm_step hu' h₁).1
  rw [step_three hu' h₁ h₂,step_three hu ht h₁] at h₃
  norm_num at h₃

end CompleteViews.Floor

end Directions
