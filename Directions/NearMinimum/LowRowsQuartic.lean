module

public import Directions.NearMinimum.LowRowsNonzero

/-!
# A quartic from the square of the missing value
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

theorem unit_power {z : ℂ} (hz : ‖z‖=1) (j : ℕ) : ‖z^j‖=1 := by rw [norm_pow,hz,one_pow]

theorem vertex_pair {u v w : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ((u+(v+w))^2-(u^2+(v^2+w^2)))/2 = u*(v*w)*conj (u+(v+w)) := by
  simp only [map_add]
  linear_combination -v*w*unit_conj hu-u*w*unit_conj hv-u*v*unit_conj hw

namespace Charted
variable (h : Charted X A V W)
include h

theorem vertex_prod (j : ℕ) : ‖mass V^j‖=1 := by
  apply unit_power
  rw [mass,norm_prod]
  exact prod_eq_one fun _ hm => h.unit_vertex hm

theorem pair (j : ℕ) :
    (powerSum V j^2-powerSum V (2*j))/2=mass V^j*conj (powerSum V j) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp h.three
  have hu (x) (hx : x∈({a,b,c} : Finset ℂˣ)) :=
    unit_power (h.unit_vertex (v:=x) (he.symm ▸ hx)) j
  rw [he]
  simp only [powerSum,mass,hab,hac,hbc,mem_insert,mem_singleton,not_false_eq_true,
    or_self,sum_insert,sum_singleton,prod_insert,prod_singleton,mul_pow,
    show 2*j=j*2 by omega,pow_mul]
  exact vertex_pair (hu a (by simp)) (hu b (by simp)) (hu c (by simp))

end Charted

def quadAt (a b c d e z : ℂ) : Prop := a*z^4+b*z^3+c*z^2+d*z+e=0

theorem square_equation {y z w x t w₂ x₂ t₂ T : ℂ}
    (hv : (t^2-t₂)/2=T*conj t) (he : y=par w x t z) (he' : y^2=par w₂ x₂ t₂ (z^2)) :
    quadAt (T*conj t) (-(x*t)) ((x^2+x₂)/2+w*t) (-(x*w)) ((w^2-w₂)/2) z := by
  rw [he] at he'
  unfold par at he'
  unfold quadAt
  linear_combination he'/2-z^4*hv

namespace SingleGap
variable (h : SingleGap X A V W)
include h

theorem square (j : ℕ) (p) (hp : p∈raised A j) :
    quadAt (mass V^j*conj (powerSum V j)) (-(powerSum X j*powerSum V j))
      ((powerSum X j^2+powerSum X (2*j))/2+powerSum W j*powerSum V j)
      (-(powerSum X j*powerSum W j)) ((powerSum W j^2-powerSum W (2*j))/2) p := by
  obtain ⟨a,ha,rfl⟩ := mem_raised.mp hp
  apply square_equation (h.pair j) (h.equation ha j)
  rw [←pow_mul,←pow_mul,mul_comm j 2]
  exact h.equation ha _

theorem four : A.card≤4 := by
  rw [←raised_one]
  refine Polar.quartic_le (fun he => ?_) (h.square 1)
  exact mul_ne_zero (pow_ne_zero _ (mass_ne V)) (by simpa using h.nonzero) he.1

end SingleGap

end CompleteViews.Floor

end Directions
