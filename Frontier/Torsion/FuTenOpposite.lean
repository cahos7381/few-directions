/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenFactor

/-!
# A negative diagonal entry fixes the phase in the six-point family
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {m : ℕ} {ω t z v x y : ℂ} {σ : ℂ ≃+* ℂ}

def poleNum (ω z : ℂ) := ω*z+ω-z^2
def poleDen (ω z : ℂ) := ω^2*z^2+ω^2*z-1

theorem front_eq (hw : IsPrimitiveRoot ω 3) :
    poleNum (ω^2) (z^2)+(poleNum ω z)^2=2*front ω z := by
  unfold poleNum front
  linear_combination (2*z^2+2*z+2)*cube_sum hw

theorem middle_eq (hw : IsPrimitiveRoot ω 3) :
    poleNum ω z*poleDen ω z-z^2=middle ω z := by
  unfold poleNum poleDen middle
  linear_combination (ω*z^3+2*ω*z^2+ω*z-z^4-2*z^3-2*z^2-z)*cube_sum hw

theorem back_eq (hw : IsPrimitiveRoot ω 3) :
    poleDen (ω^2) (z^2)+(poleDen ω z)^2=2*back ω z := by
  unfold poleDen back
  linear_combination (2*ω^2*z^4+2*ω^2*z^3+2*ω^2*z^2-2*ω*z^4-2*ω*z^3-2*ω*z^2-2*z^2-2*z)*cube_sum hw

theorem chord_phase (hw : IsPrimitiveRoot ω 3) (hz : z≠0)
    (hs : σ z=z^2) (ho : σ ω=ω^2) (hx : σ x= -(x^2)) (hy : σ y= -(y^2))
    (h : z*(x+y)=poleNum ω z+poleDen ω z*(x*y)) : z^5=1 ∨ z^7=1 := by
  have hv : σ (x*y)=(x*y)^2 := by rw [map_mul,hx,hy,neg_mul_neg,mul_pow]
  have h₁ : z^2*(-(x^2)+ -(y^2))=poleNum (ω^2) (z^2)+poleDen (ω^2) (z^2)*(x*y)^2 := by
    have he := congrArg σ h
    rw [map_mul,map_add,map_add,map_mul,hv,hs,hx,hy] at he
    simpa only [poleNum,poleDen,map_mul,map_add,map_sub,map_pow,map_one,hs,ho] using he
  apply phase hw hz hs ho hv
  linear_combination (-(z*(x+y)+poleNum ω z+poleDen ω z*(x*y))*h-h₁-
    front_eq (z:=z) hw-2*x*y*middle_eq (z:=z) hw-(x*y)^2*back_eq (z:=z) hw)/2

end Ten

open Ten
variable {m : ℕ} {ω t z x y : ℂ}

namespace Shape
variable (s : Shape m ω t)
include s

theorem numerator (hz : t=ω*z) : z*tip ω t=poleNum ω z := by
  have hw := s.nw
  have hn : z≠0 := right_ne_zero_of_mul (hz ▸ s.nt)
  rw [hz,tip,poleNum]
  field_simp
  linear_combination -z^2*s.third

theorem denominator (hz : t=ω*z) : z*conj (tip ω t)=poleDen ω z := by
  have hw := s.nw
  have hn : z≠0 := right_ne_zero_of_mul (hz ▸ s.nt)
  rw [s.mirror,dual,hz,poleDen]
  field_simp
  ring

theorem lower (hz : t=ω*z) (hx : x^m= -1) (hy : y^m= -1) (h : (pole ω t).Holds x y) :
    z^5=1 ∨ z^7=1 := by
  have hv : z^m=1 := by have := s.phase;rw [hz,mul_pow,s.power,one_mul] at this;exact this
  obtain ⟨σ,hσ⟩ := powers s.pos s.odd.coprime_two_left
  have lift (u : ℂ) (hu : u^m= -1) : σ u= -(u^2) := by
    have hh := hσ (-u) (by rw [s.odd.neg_pow,hu,neg_neg])
    rw [map_neg,neg_sq] at hh
    exact neg_eq_iff_eq_neg.mp hh
  apply chord_phase s.cube (unit_ne (root_unit s.pos hv))
    (hσ _ hv) (hσ _ s.power) (lift _ hx) (lift _ hy)
  rw [←s.numerator hz,←s.denominator hz]
  rw [pole,ray_iff] at h
  linear_combination -z*h

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
