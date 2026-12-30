/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveOrbit

/-!
# Each inverse-symmetric triangle has one of two shapes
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

variable {M N : Multiset ℂ} {m : ℕ} {x y z ω : ℂ}

def packet (ω x : ℂ) : Multiset ℂ := x ::ₘ (ω/x) ::ₘ (ω^2/x) ::ₘ 0
def Kind (m : ℕ) (ω : ℂ) (M : Multiset ℂ) : Prop :=
  M.sum=0 ∨ ∃ x, x^m=1 ∧ M=packet ω x

theorem cube_nonzero (hw : IsPrimitiveRoot ω 3) : ω≠0 :=
  unit_ne (root_unit (by decide) hw.pow_eq_one)

theorem packet_sum (hw : IsPrimitiveRoot ω 3) (x : ℂ) : (packet ω x).sum=x-x⁻¹ := by
  simp [packet,div_eq_mul_inv]
  linear_combination x⁻¹*cube_sum hw

theorem packet_prod (hw : IsPrimitiveRoot ω 3) (x : ℂ) : (packet ω x).prod=x⁻¹ := by
  by_cases hx : x=0
  · simp [hx,packet]
  simp [packet]
  field_simp
  exact hw.pow_eq_one

theorem packet_right (hw : IsPrimitiveRoot ω 3) (hx : x≠0) (hy : y=ω*x) (hz : z=ω/x) :
    x ::ₘ y ::ₘ z ::ₘ 0=packet ω z := by
  have h := cube_nonzero hw
  have h₁ : ω/z=x := by rw [hz];field_simp
  have h₂ : ω^2/z=y := by rw [hz,hy];field_simp
  rw [packet,h₁,h₂,Multiset.cons_swap y z,Multiset.cons_swap x z]

theorem packet_left (hw : IsPrimitiveRoot ω 3) (hx : x≠0) (hy : y=ω^2/x) (hz : z=ω^2*x) :
    x ::ₘ y ::ₘ z ::ₘ 0=packet ω y := by
  have h := cube_nonzero hw
  have h₁ : ω/y=z := by
    rw [hy,hz]
    field_simp
    linear_combination -hw.pow_eq_one
  have h₂ : ω^2/y=x := by rw [hy];field_simp
  rw [packet,h₁,h₂,Multiset.cons_swap x y,Multiset.cons_swap x z]

theorem aligned_kind (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (hx : x^m=1)
    (hy : y^m=1) (hz : z^m=1)
    (he : echo y=echo (ω*x)) (hf : echo z=echo (ω^2*x)) :
    ω^m=1 ∧ Kind m ω (x ::ₘ y ::ₘ z ::ₘ 0) := by
  have hp := positive hm
  have hu := root_unit hp hx
  have hw' := root_unit (by decide) hw.pow_eq_one
  have h₁ := (echo_iff (root_unit hp hy) (by rw [norm_mul,hw',hu,mul_one])).mp he
  have h₂ := (echo_iff (root_unit hp hz) (by rw [norm_mul,norm_pow,hw',hu,one_pow,mul_one])).mp hf
  have h : (ω*x)^m=1 := by
    rcases h₁ with h|h
    · rwa [←h]
    rw [h,←map_pow] at hy
    exact (map_eq_one_iff _ (starRingEnd ℂ).injective).mp hy
  rw [mul_pow,hx,mul_one] at h
  have hc : conj ω=ω^2 := by simpa using conj_power (i:=1) (j:=2) hw (by decide) (by decide)
  have hd : conj (ω^2)=ω := by simpa using conj_power (i:=2) (j:=1) hw (by decide) (by decide)
  rw [map_mul,hc,←Complex.inv_eq_conj hu,←div_eq_mul_inv] at h₁
  rw [map_mul,hd,←Complex.inv_eq_conj hu,←div_eq_mul_inv] at h₂
  refine ⟨h,?_⟩
  rcases h₁ with hy'|hy' <;> rcases h₂ with hz'|hz'
  · left
    simp [hy',hz']
    linear_combination x*cube_sum hw
  · exact Or.inr ⟨z,hz,packet_right hw (unit_ne hu) hy' hz'⟩
  · exact Or.inr ⟨y,hy,packet_left hw (unit_ne hu) hy' hz'⟩
  exact Or.inr ⟨x,hx,by rw [packet,hy',hz',Multiset.cons_swap (ω^2/x) (ω/x)]⟩

theorem classify_kind (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (hx : x^m=1)
    (hy : y^m=1) (hz : z^m=1) (hs : echo x+echo y+echo z=0) :
    ω^m=1 ∧ Kind m ω (x ::ₘ y ::ₘ z ::ₘ 0) := by
  rcases orbit_pair hm hw hx hy hz hs with ⟨h,k⟩|⟨h,k⟩
  · exact aligned_kind hm hw hx hy hz h k
  rw [Multiset.cons_swap y z]
  exact aligned_kind hm hw hx hz hy k h

end Panel
end Fu

end Directions.BandGap.Lift
