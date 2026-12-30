/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuUnpaired

/-!
# A quadratic in chord products and a degree-ten elimination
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

variable {a b c A B C t z ω : ℂ} {σ : ℂ ≃+* ℂ}

def resultant (a b c A B C : ℂ) :=
  (c^2*A-a^2*C)^2-(c^2*B-(2*a*c-b^2)*C)*((2*a*c-b^2)*A-a^2*B)

theorem quadratic {v : ℂ} (h : a+b*v+c*v^2=0)
    (k : A+B*v^2+C*(v^2)^2=0) : resultant a b c A B C=0 := by
  let d := 2*a*c-b^2
  have h₁ : a^2+d*v^2+c^2*(v^2)^2=0 := by
    unfold d
    linear_combination (a-b*v+c*v^2)*h
  let X := c^2*A-a^2*C
  let Y := c^2*B-d*C
  let Z := d*A-a^2*B
  have he : X+Y*v^2=0 := by unfold X Y;linear_combination c^2*k-C*h₁
  have hf : Z-Y*(v^2)^2=0 := by unfold Y Z;linear_combination d*k-B*h₁
  change X^2-Y*Z=0
  linear_combination (X-Y*v^2)*he-Y*hf

def residual (ω z : ℂ) : ℂ :=
  -2*ω*z^9-4*ω*z^8-3*ω*z^7+ω*z^5-3*ω*z^4-5*ω*z^3-2*ω*z^2+ω+z^10-2*z^8-5*z^7-3*z^6+z^5-3*z^3-4*z^2-2*z

def traceTest (t : ℂ) : ℂ :=
  t^10+2*t^9-6*t^8-13*t^7+11*t^6+32*t^5+2*t^4-29*t^3-20*t^2-4*t+1

set_option maxHeartbeats 600000 in
theorem no_trace (h : traceTest t=0) (hs : σ t=t^2-2) : False := by
  unfold traceTest at h
  have ht := congrArg σ h
  simp only [map_add,map_mul,map_pow,map_sub,map_one,map_zero,map_ofNat,hs] at ht
  have h₀ : (323575946706:ℂ)=0 := by
    linear_combination (-93675768560*t^19-13107974442*t^18+1689444294207*t^17+227165290731*t^16-12969119861860*t^15-1673955006310*t^14+55360925293647*t^13+6869660054755*t^12-144202449191896*t^11-17309991152203*t^10+236757925301398*t^9+27851853143951*t^8-243878264782193*t^7-28677228507026*t^6+150839789818124*t^5+18113850014796*t^4-49935914173177*t^3-6240706316664*t^2+6170433280363*t+990877451224)*h+(93675768560*t^9+200459511562*t^8-539119122603*t^7-1294215508961*t^6+880084563920*t^5+3120482855035*t^4+563322561917*t^3-2644131898844*t^2-2206923475467*t-667301504518)*ht
  norm_num at h₀

set_option maxHeartbeats 700000 in
theorem residual_ne (hw : IsPrimitiveRoot ω 3) (hz : z≠0)
    (hs : σ z=z^2) : residual ω z≠0 := by
  intro h
  unfold residual at h
  have hN : z^20+2*z^19+4*z^18+5*z^17+8*z^16+13*z^15+20*z^14+26*z^13+27*z^12+26*z^11+25*z^10+26*z^9+27*z^8+26*z^7+20*z^6+13*z^5+8*z^4+5*z^3+4*z^2+2*z+1=0 := by
    linear_combination (2*ω*z^9+4*ω*z^8+3*ω*z^7-ω*z^5+3*ω*z^4+5*ω*z^3+2*ω*z^2-ω+z^10+2*z^9+2*z^8-2*z^7-3*z^6+3*z^4+2*z^3-2*z^2-2*z-1)*h+(4*z^18+16*z^17+28*z^16+24*z^15+5*z^14+4*z^13+38*z^12+66*z^11+47*z^10+2*z^9-9*z^8+20*z^7+37*z^6+22*z^5-2*z^4-10*z^3-4*z^2+1)*cube_sum hw
  apply no_trace (σ:=σ) (t:=z+z⁻¹)
  · unfold traceTest
    field_simp
    linear_combination hN
  rw [map_add,map_inv₀,hs]
  field_simp
  ring

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
