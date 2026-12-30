/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixEcho

/-!
# Elimination for a sum of two conjugate pairs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

namespace Septic
variable {B U H : ℂ}

def first (B : ℂ) : ℂ := 3*B^7-47*B^6+295*B^5-839*B^4+1239*B^3-988*B^2+400*B-64

def last (H : ℂ) : ℂ := 3*H^7+4*H^6+3*H^5-2*H^4-96*H^3-209*H^2+54*H+311

/-- Successive totals of two doubled conjugate-pair sums. -/
def link (B U : ℂ) : Prop := B*U^2-(B^2-6*B+4)*U-2*B=0

/-- A single quadratic norm identity used in both eliminations. -/
theorem norm {a b c p q z : ℂ} (h : a*z^2-b*z+c=0) (hu : p+q*z=0) :
    a*p^2+b*p*q+c*q^2=0 := by
  linear_combination q^2*h+(a*p-a*q*z+b*q)*hu

set_option maxHeartbeats 800000 in
theorem eliminate (he : link B U)
    (hf : link (U^2) ((U^2+2*B*U-B^2+8*B-8)/2)) :
    B=0 ∨ B=1 ∨ B=4 ∨ first B=0 := by
  let a : ℂ := 8*B^8-93*B^7+500*B^6-1410*B^5+2160*B^4-1808*B^3+768*B^2-128*B
  let b : ℂ := 4*B^9-72*B^8+572*B^7-2507*B^6+6546*B^5-10460*B^4+10272*B^3-6016*B^2+1920*B-256
  unfold link at he hf
  have h : a+b*U=0 := by
    unfold a b
    linear_combination B^5*hf-(
      (16*B^7-190*B^6+1032*B^5-2852*B^4+4320*B^3-3616*B^2+1536*B-256) +
      (-B^7+26*B^6-104*B^5+312*B^4-448*B^3+288*B^2-64*B)*U^1 +
      (3*B^6+12*B^5-34*B^4+48*B^3-16*B^2)*U^2 +
      (-B^5+6*B^4-4*B^3)*U^3 +
      (-B^4)*U^4)*he/4
  have ht := norm (c:=-2*B) (b:=B^2-6*B+4) (a:=B) (z:=U)
    (by linear_combination he) h
  have hh : 4*B^5*(B-1)^3*(B-4)^3*first B=0 := by
    unfold a b at ht
    unfold first
    linear_combination ht
  simpa only [mul_eq_zero,pow_eq_zero_iff (by decide : (5:ℕ)≠0),
    pow_eq_zero_iff (by decide : (3:ℕ)≠0),sub_eq_zero,show (4:ℂ)≠0 by norm_num,
    false_or,or_assoc] using hh

set_option maxHeartbeats 600000 in
theorem project (he : B^2-(H+6)*B+4=0) (hf : first B=0) : last H=0 := by
  let c : ℂ := -12*H^5-172*H^4-796*H^3-1996*H^2-4924*H-6552
  let d : ℂ := 3*H^6+61*H^5+445*H^4+1593*H^3+3981*H^2+8364*H+8576
  have h : c+d*B=0 := by
    unfold first at hf
    unfold c d
    linear_combination hf-(
      (3*H^5+43*H^4+199*H^3+499*H^2+1231*H+1622) +
      (3*H^4+25*H^3+61*H^2+161*H+389)*B^1 +
      (3*H^3+7*H^2+31*H-69)*B^2 +
      (3*H^2-11*H+109)*B^3 +
      (3*H-29)*B^4 +
      (3)*B^5)*he
  have ht := norm (c:=4) (b:=H+6) (a:=1) (z:=B) (by linear_combination he) h
  unfold c d at ht
  unfold last
  linear_combination -ht/64

set_option maxHeartbeats 600000 in
theorem incompatible {σ : ℂ ≃+* ℂ} (hs : σ H=H^2-2) (he : last H=0) : False := by
  unfold last at he
  have h₂ := congrArg σ he
  simp only [map_zero,map_add,map_sub,map_mul,map_ofNat,map_pow,hs] at h₂
  have hh : (10954239930997983004401369019940:ℂ)=0 := by
    linear_combination (-692591895664340711352442137*H^13+1939754200387001798624554857*H^12+6191705844590199310085312604*H^11-19101354194335651616498710226*H^10-23756257267299018115989973644*H^9+80742716311810490483207185096*H^8+50842686148799917803463438074*H^7-190439277322839115123999379714*H^6-39551675816157063471175694388*H^5+202013855318617530412749926344*H^4+29134167394757173590291666363*H^3-123269671237382498710250463073*H^2-10902946469610757461075029094*H+67294231794787679428649249658)*he+
      (692591895664340711352442137*H^6-1016298339501214183487965341*H^5+687377795639788013565323459*H^4-4428848029629889393988783847*H^3-16918802901913408181116580777*H^2+2008860866690819163245664738*H+82431951712239547916599567138)*h₂
  norm_num at hh

end Septic
end Six
end Fu

end Directions.BandGap.Lift
