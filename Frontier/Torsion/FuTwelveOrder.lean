/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveEndRatio

/-!
# The phase of the surviving involution has order fifteen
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

variable {m : ℕ} {ω t x : ℂ}

namespace Shape
variable (s : Shape m ω t)
include s

theorem no_other_cube (ha : Alone (2*m) (pole ω t)) : t^3≠ω^2 := by
  intro h
  have hh : (t^4)^2=ω*t^2 := by
    rw [show (t^4)^2=(t^3)^2*t^2 by ring,h]
    linear_combination t^2*s.fourth
  have he : tip ω t=conj (tip ω t)*(t^4)^2 := by
    rw [s.mirror,tip,dual,hh]
    have ht := s.nt
    field_simp
    linear_combination -(1+ω^2*t)*h-t^3*s.third-t*s.fourth
  have hp : (pole ω t).Holds (t^4) (-(t^4)) := by
    rw [pole,ray_iff]
    linear_combination he
  have hu : (t^4)^(2*m)=1 := by rw [←pow_mul,mul_comm,pow_mul,doubled_root s.phase,one_pow]
  exact ha _ _ hu (by rw [pow_mul,neg_sq,←pow_mul,hu]) hp (by rw [neg_neg];exact ray_symm hp)

theorem fifth (ha : Alone (2*m) (pole ω t))
    (hc : 11≤(dom (pole ω t) (2*m)).card) (hp : 4≤(squareCell m (pole ω t) 1 1).card) :
    t^5=ω^2 := by
  obtain ⟨z,hz,h⟩ := s.phase_ratio ha hc hp
  obtain ⟨σ,hσ⟩ := powers s.pos s.odd.coprime_two_left
  have he := s.factor hσ (by rw [h,map_mul,hσ _ hz];ring)
  have h₁ : t≠1 := by intro e;exact s.off (by rw [e,one_pow])
  have h₂ : t≠ω^2 := by
    intro e
    exact s.off (by rw [e,←pow_mul,mul_comm (2:ℕ),pow_mul,s.third,one_pow])
  have h₃ : t+1≠0 := fun h => never_neg s.phase (one_pow m) s.odd (eq_neg_of_add_eq_zero_left h)
  have hv := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h₁))
    (pow_ne_zero 2 (sub_ne_zero.mpr h₂))) h₃) (sub_ne_zero.mpr (s.no_other_cube ha))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hv)

end Shape

theorem primitive_phase (s : Shape m ω (x^2)) (hx : x^m=1)
    (ha : Alone (2*m) (pole ω (x^2))) (hc : 11≤(dom (pole ω (x^2)) (2*m)).card)
    (hp : 4≤(squareCell m (pole ω (x^2)) 1 1).card) :
    x^5=ω ∧ IsPrimitiveRoot x 15 := by
  have he := s.fifth ha hc hp
  rw [←pow_mul,mul_comm (2:ℕ),pow_mul] at he
  have h₅ : x^5=ω := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right
    (never_neg (by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]) s.power s.odd)
  have h₁₅ : x^15=1 := by rw [show 15=5*3 by decide,pow_mul,h₅,s.third]
  have h₃ : x^3≠1 := fun e => s.off (by rw [←pow_mul,mul_comm (2:ℕ),pow_mul,e,one_pow])
  refine ⟨h₅,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  have hw := pow_orderOf_eq_one x
  have hd := orderOf_dvd_of_pow_eq_one h₁₅
  have hv : 3∣orderOf x := s.cube.dvd_of_pow_eq_one _
    (by rw [←h₅,←pow_mul,mul_comm,pow_mul,hw,one_pow])
  have hn := Nat.le_of_dvd (by decide) hd
  generalize orderOf x = k at *
  interval_cases k <;> first | rfl | exact (h₃ hw).elim | exact False.elim (by revert hd hv;decide)

theorem lift_phase (hx : IsPrimitiveRoot x 15) : ∃ w : ℂ,IsPrimitiveRoot w 60 ∧ w^4=x := by
  obtain ⟨u,hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u 60 := ⟨_,Complex.isPrimitiveRoot_exp 60 (by decide)⟩
  have hp : IsPrimitiveRoot (u^4) 15 :=
    hu.pow_of_dvd (by decide : (4:ℕ)≠0) (by decide : 4∣60)
  obtain ⟨j,_,hj⟩ := hp.eq_pow_of_pow_eq_one hx.pow_eq_one
  have hq : j.Coprime 15 := (hp.pow_iff_coprime (by decide) j).mp (hj.symm ▸ hx)
  obtain ⟨i,h₄,h₁₅⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 4 15) 1 j
  have h₁ : i.Coprime 4 := h₄.gcd_eq.trans (Nat.coprime_one_left _)
  have h₂ : i.Coprime 15 := h₁₅.gcd_eq.trans hq
  refine ⟨u^i,hu.pow_of_coprime _ (h₁.mul_right h₂),?_⟩
  rw [←pow_mul,mul_comm i,pow_mul,pow_eq_pow_of_modEq h₁₅ hp.pow_eq_one,hj]

end Panel
end Fu

end Directions.BandGap.Lift
