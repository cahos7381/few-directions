/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenResultant

/-!
# The fifth and seventh roots in the six-point family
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

variable {z ω : ℂ} {σ : ℂ ≃+* ℂ}

def front (ω z : ℂ) := -ω*z^3-2*ω*z^2-ω*z-ω-z^2-z-1
def middle (ω z : ℂ) := ω*z^4+ω*z^3-ω*z-ω+z^4+2*z^3+2*z^2+z
def back (ω z : ℂ) := ω*z^4+ω*z^3+2*ω*z^2+ω*z+z^2+z

def five (z : ℂ) := z^4+z^3+z^2+z+1
def seven (z : ℂ) := z^6+z^5+z^4+z^3+z^2+z+1

set_option maxHeartbeats 5500000 in
theorem factor (hw : IsPrimitiveRoot ω 3)
    (h : resultant (front ω z) (middle ω z) (back ω z)
      (front (ω^2) (z^2)) (middle (ω^2) (z^2)) (back (ω^2) (z^2))=0) :
    4*ω*z^4*(five z)^2*seven z*residual ω z=0 := by
  unfold resultant front middle back at h
  unfold five seven residual
  linear_combination -h+(-4*ω^5*z^30-20*ω^5*z^29-72*ω^5*z^28-184*ω^5*z^27-396*ω^5*z^26-704*ω^5*z^25-1108*ω^5*z^24-1540*ω^5*z^23-1948*ω^5*z^22-2208*ω^5*z^21-2264*ω^5*z^20-2040*ω^5*z^19-1556*ω^5*z^18-840*ω^5*z^17+840*ω^5*z^15+1556*ω^5*z^14+2040*ω^5*z^13+2264*ω^5*z^12+2208*ω^5*z^11+1948*ω^5*z^10+1540*ω^5*z^9+1108*ω^5*z^8+704*ω^5*z^7+396*ω^5*z^6+184*ω^5*z^5+72*ω^5*z^4+20*ω^5*z^3+4*ω^5*z^2-4*ω^4*z^28-32*ω^4*z^27-140*ω^4*z^26-404*ω^4*z^25-912*ω^4*z^24-1720*ω^4*z^23-2844*ω^4*z^22-4216*ω^4*z^21-5676*ω^4*z^20-7044*ω^4*z^19-8116*ω^4*z^18-8776*ω^4*z^17-8900*ω^4*z^16-8540*ω^4*z^15-7708*ω^4*z^14-6600*ω^4*z^13-5288*ω^4*z^12-3992*ω^4*z^11-2776*ω^4*z^10-1804*ω^4*z^9-1052*ω^4*z^8-560*ω^4*z^7-252*ω^4*z^6-104*ω^4*z^5-32*ω^4*z^4-8*ω^4*z^3+4*ω^3*z^29+20*ω^3*z^28+72*ω^3*z^27+180*ω^3*z^26+356*ω^3*z^25+568*ω^3*z^24+760*ω^3*z^23+860*ω^3*z^22+812*ω^3*z^21+628*ω^3*z^20+360*ω^3*z^19+156*ω^3*z^18+76*ω^3*z^17+212*ω^3*z^16+472*ω^3*z^15+828*ω^3*z^14+1088*ω^3*z^13+1240*ω^3*z^12+1180*ω^3*z^11+1008*ω^3*z^10+732*ω^3*z^9+476*ω^3*z^8+252*ω^3*z^7+116*ω^3*z^6+36*ω^3*z^5+8*ω^3*z^4-4*ω^2*z^28-20*ω^2*z^27-60*ω^2*z^26-124*ω^2*z^25-212*ω^2*z^24-352*ω^2*z^23-572*ω^2*z^22-928*ω^2*z^21-1424*ω^2*z^20-2084*ω^2*z^19-2788*ω^2*z^18-3440*ω^2*z^17-3820*ω^2*z^16-3884*ω^2*z^15-3548*ω^2*z^14-2956*ω^2*z^13-2184*ω^2*z^12-1456*ω^2*z^11-844*ω^2*z^10-444*ω^2*z^9-196*ω^2*z^8-84*ω^2*z^7-36*ω^2*z^6-24*ω^2*z^5-12*ω^2*z^4-4*ω^2*z^3+4*ω*z^28+12*ω*z^27+16*ω*z^26-4*ω*z^25-56*ω*z^24-148*ω*z^23-276*ω*z^22-456*ω*z^21-664*ω*z^20-904*ω*z^19-1144*ω*z^18-1372*ω*z^17-1504*ω*z^16-1508*ω*z^15-1336*ω*z^14-1044*ω*z^13-676*ω*z^12-328*ω*z^11-56*ω*z^10+88*ω*z^9+132*ω*z^8+112*ω*z^7+72*ω*z^6+32*ω*z^5+8*ω*z^4-4*z^23-20*z^22-64*z^21-152*z^20-300*z^19-508*z^18-760*z^17-1012*z^16-1212*z^15-1308*z^14-1276*z^13-1120*z^12-880*z^11-612*z^10-372*z^9-192*z^8-80*z^7-24*z^6-4*z^5)*cube_sum hw

theorem phase {v : ℂ} (hw : IsPrimitiveRoot ω 3) (hz : z≠0)
    (hs : σ z=z^2) (ho : σ ω=ω^2) (hv : σ v=v^2)
    (h : front ω z+middle ω z*v+back ω z*v^2=0) :
    z^5=1 ∨ z^7=1 := by
  have hh := congrArg σ h
  have hk : front (ω^2) (z^2)+middle (ω^2) (z^2)*v^2+back (ω^2) (z^2)*(v^2)^2=0 := by
    simpa only [front,middle,back,map_zero,map_add,map_mul,map_sub,map_neg,map_pow,map_one,
      map_ofNat,hs,ho,hv] using hh
  have he := factor hw (quadratic h hk)
  have hn : 4*ω*z^4≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (cube_nonzero hw)) (pow_ne_zero _ hz)
  rw [mul_eq_zero,or_iff_left (residual_ne hw hz hs),mul_eq_zero,mul_eq_zero,
    or_iff_right hn,pow_eq_zero_iff (by decide : (2:ℕ)≠0)] at he
  rcases he with h₅|h₇
  · left
    unfold five at h₅
    linear_combination (z-1)*h₅
  right
  unfold seven at h₇
  linear_combination (z-1)*h₇

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
