/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveCells

/-!
# The saturated diagonal constrains the parameter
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

variable {m : ℕ} {ω t : ℂ} {σ : ℂ ≃+* ℂ}

def num (ω t : ℂ) : ℂ := -t^3-(2*ω+1)*t^2+t+ω
def den (ω t : ℂ) : ℂ := -t+(2*ω+1)*t^2+t^3-(ω+1)*t^4

namespace Shape
variable (s : Shape m ω t)
include s

theorem rotate : ω^2= -1-ω := by linear_combination cube_sum s.cube

theorem parameter (hs : Shift m σ) :
    t^2*(σ (tip ω t)+(tip ω t)^2)=2*num ω t ∧
    t^2*(σ (conj (tip ω t))+(conj (tip ω t))^2)=2*den ω t := by
  have hx : σ ω= -1-ω := (hs _ s.power).trans s.rotate
  have ht := s.nt
  have hp : t*tip ω t=ω*t-(-1-ω)*(t^2-1) := by
    rw [tip,s.rotate]
    field_simp
  have hq : t*conj (tip ω t)=(-1-ω)*t+ω*(t^2-1) := by
    rw [s.mirror,dual,s.rotate]
    field_simp
  have hb (a : ℂ) : t^2*(σ a+a^2)=σ (t*a)+(t*a)^2 := by
    rw [map_mul,hs _ s.phase,mul_pow,mul_add]
  rw [hb,hb,hp,hq]
  simp only [num,den,map_sub,map_neg,map_one,map_mul,map_add,map_pow,hx,hs _ s.phase]
  constructor
  · linear_combination (t^4+2*t^3-t^2-2*t+1)*cube_sum s.cube
  linear_combination (t^4-2*t^3-t^2+2*t+1)*cube_sum s.cube

theorem phase_ratio (ha : Alone (2*m) (pole ω t))
    (hc : 11≤(dom (pole ω t) (2*m)).card) (hp : 4≤(squareCell m (pole ω t) 1 1).card) :
    ∃ z, z^m=1 ∧ num ω t=den ω t*z := by
  obtain ⟨σ,hσ⟩ := power_galois s.twopos (twice_coprime s.odd)
  have hs : Shift m σ := by
    intro x hx
    rw [hσ _ ((mem_roots s.twopos).mpr (doubled_root hx)),pow_add,hx,one_mul]
  have q := s.plane hσ
  obtain ⟨-,z,hz,he⟩ := (diagonal_product q (Or.inr rfl : Sign (-1))).2 (s.full_diagonal ha hc hp q)
  have hv : σ (tip ω t)+(tip ω t)^2=(σ (conj (tip ω t))+(conj (tip ω t))^2)*z := by
    simp only [foot,head,ray] at he
    linear_combination he
  obtain ⟨hu,hw⟩ := s.parameter hs
  exact ⟨z,hz,by linear_combination (t^2*hv-hu+z*hw)/2⟩

set_option maxHeartbeats 900000 in
theorem factor (hs : Shift m σ) (h : σ (num ω t)*(den ω t)^2=σ (den ω t)*(num ω t)^2) :
    (t-1)^2*(t-ω^2)^2*(t+1)*(t^3-ω^2)*(t^5-ω^2)=0 := by
  have hx : σ ω= -1-ω := (hs _ s.power).trans s.rotate
  simp only [num,den,map_sub,map_add,map_neg,map_mul,map_pow,map_one,map_ofNat,hx,hs _ s.phase] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) s.nw)
    (pow_ne_zero 2 s.nt))
  rw [s.rotate]
  linear_combination -(t-ω)*h+(-t^15+ω*t^14+2*t^14+4*ω*t^13+t^13+2*ω^2*t^12-
    9*ω*t^12-8*t^12-4*ω*t^11+3*t^11+6*ω^2*t^10+19*ω*t^10+8*t^10-2*ω^2*t^9-
    8*ω*t^9-5*t^9-14*ω^2*t^8-7*ω*t^8+4*t^8+12*ω*t^7+t^7+6*ω^2*t^6-7*ω*t^6-
    8*t^6+2*ω^3*t^5+4*ω^2*t^5-2*ω*t^5+3*t^5-2*ω^3*t^4-8*ω^2*t^4-ω*t^4+2*t^4-
    2*ω^3*t^3-2*ω^2*t^3-t^3+2*ω^3*t^2+6*ω^2*t^2+3*ω*t^2)*cube_sum s.cube

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
