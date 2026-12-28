module

public import Directions.Margin.Mantle27TorusUniform

/-!
# A normalized equation for the unrotated first coordinate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

structure Quad where
  d : ℂ
  e : ℂ
  f : ℂ
  hd : d ≠ 0
  hf : f ≠ 0

namespace Quad

variable (Q : Quad) {x y v : ℂ} {S : Finset (ℂ × ℂ)}

def poly : ℂ[X] := C Q.d*X^2+C Q.e*X+C Q.f

def Holds (x y : ℂ) := P x * Q.poly.eval y = y

theorem poly_degree : Q.poly.natDegree = 2 := natDegree_quadratic Q.hd
theorem poly_eval (y : ℂ) : Q.poly.eval y = Q.d*y^2+Q.e*y+Q.f := by simp [poly]

theorem rect (hx : x ≠ 0) : Q.Holds x y ↔
    ((-1)*x^2+2*x+(-1))*(Q.d*y^2+Q.e*y+Q.f)=(-1)*x*y := by
  unfold Holds
  rw [Q.poly_eval]
  constructor
  · intro h
    have ht := P_times hx
    linear_combination -x*h + (Q.d*y^2+Q.e*y+Q.f)*ht
  intro h
  apply mul_left_cancel₀ hx
  rw [← mul_assoc,P_times hx]
  linear_combination -h

def shift (v : ℂ) (hv : v ≠ 0) : Quad :=
  ⟨Q.d/v,Q.e,Q.f*v,div_ne_zero Q.hd hv,mul_ne_zero Q.hf hv⟩

theorem shift_iff (hv : v ≠ 0) :
    (Q.shift v hv).Holds x (v*y) ↔ Q.Holds x y := by
  unfold Holds
  rw [poly_eval,poly_eval]
  have h : (Q.shift v hv).d*(v*y)^2+(Q.shift v hv).e*(v*y)+(Q.shift v hv).f =
      v*(Q.d*y^2+Q.e*y+Q.f) := by
    simp only [shift]
    field_simp
  rw [h,mul_left_comm,mul_right_inj' hv]

theorem y_pair (hx : ∀ p ∈ S, p.1 ≠ 0) (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    S.card ≤ (S.image Prod.snd).card*2 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  obtain ⟨B,_,_,_,_,_,h₂⟩ := rectangle_data Q.hd Q.hf hm hm hm
    (show Q.e ≠ 0 ∨ (2:ℂ) ≠ 0 from .inr (by norm_num))
  rw [← card_image_of_injective S (Equiv.prodComm ℂ ℂ).injective]
  have hf' : (S.image (Equiv.prodComm ℂ ℂ)).image Prod.fst = S.image Prod.snd := by
    rw [image_image]; rfl
  rw [← hf']
  apply fibre_pair_count (F:=B.F)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    apply (h₂ _ _).mpr
    change (Q.d*q.2^2+Q.e*q.2+Q.f)*((-1)*q.1^2+2*q.1+(-1))=(-1)*q.2*q.1
    rw [mul_comm,(Q.rect (hx q hq)).mp (he q hq),mul_right_comm]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact hx q hq

end Quad
end Dyadic

end Directions.Biquad
