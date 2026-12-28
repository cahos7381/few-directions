module

public import Directions.NearMinimum.LowRowsMoment

/-!
# The third elementary symmetric function on short sets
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

def newtonThree (x y z : ℂ) := x^3-3*x*y+2*z

theorem newton_small (hv : V.card≤2) :
    newtonThree (powerSum V 1) (powerSum V 2) (powerSum V 3) = 0 := by
  rcases (show V.card=0 ∨ V.card=1 ∨ V.card=2 by omega) with h|h|h
  · rw [card_eq_zero.mp h]
    simp [newtonThree,powerSum]
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    simp [newtonThree,powerSum]
    ring
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  simp [newtonThree,powerSum,hab]
  ring

theorem newton_three (hv : V.card=3) (j : ℕ) :
    newtonThree (powerSum V j) (powerSum V (2*j)) (powerSum V (3*j)) = 6*mass V^j := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hv
  simp [newtonThree,powerSum,mass,hab,hac,hbc,pow_mul,mul_pow]
  ring

theorem newton_ne (hv : V.card=3) :
    newtonThree (powerSum V 1) (powerSum V 2) (powerSum V 3) ≠ 0 := by
  have he := newton_three hv 1
  simp only [mul_one,pow_one] at he
  rw [he]
  exact mul_ne_zero (by norm_num) (mass_ne V)

theorem third_eq (hv : V.card=3) (ht : powerSum V 1=0) :
    powerSum V 3=3*mass V := by
  have he := newton_three hv 1
  simp only [newtonThree,mul_one,pow_one,ht] at he
  linear_combination he/2

theorem newton_scale (a x y z : ℂ) :
    newtonThree (a^2*x) (a^4*y) (a^6*z) = a^6*newtonThree x y z := by
  unfold newtonThree
  ring

end CompleteViews.Floor

end Directions
