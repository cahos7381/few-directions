/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixThree

/-!
# Conjugate-pair sums and the first two forbidden shapes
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

variable {n : ℕ} {a b t z A B C : ℂ}

def echo (x : ℂ) : ℂ := x+conj x

theorem echo_conj (x : ℂ) : conj (echo x)=echo x := by
  simp [echo,add_comm]

theorem echo_map (hn : 0<n) (ha : a^n=1) {σ : ℂ ≃+* ℂ}
    (hs : ∀ x : ℂ, x^n=1 → σ x=x^2) : σ (echo a)=(echo a)^2-2 := by
  unfold echo
  rw [map_add,map_conj hn (mem_cyc hn ha),hs _ ha,map_pow]
  linear_combination -2*unit_conj (root_unit hn ha)

theorem echo_minus (hn : 0<n) (hc : Nat.Coprime 3 n) (ha : a^n=1) : echo a≠-1 := by
  intro h
  apply forbid_cube hn hc (mem_cyc hn ha)
  unfold echo at h
  linear_combination a*h-unit_conj (root_unit hn ha)

theorem echo_two (hn : 0<n) (ha : a^n=1) (he : echo a=2) : a=1 := by
  suffices (a-1)^2=0 by exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  unfold echo at he
  linear_combination a*he-unit_conj (root_unit hn ha)

theorem echo_gap (ht : conj t=t) (hz : ‖z‖=1) (he : (t-z)*conj (t-z)=3) :
    t^2-t*echo z=2 := by
  rw [map_sub,ht] at he
  unfold echo
  linear_combination he-unit_conj hz

theorem uneven_echo {σ : ℂ ≃+* ℂ} (ha : σ A=A^2-2) (hz : σ z=z^2-2)
    (he : (A-1)^2-(A-1)*z=2) : A=2 ∨ A=-1 := by
  have he' := congrArg σ he
  simp only [map_sub,map_mul,map_one,map_pow,map_ofNat,ha,hz] at he'
  have hu : (A-2)*(A+1)^2*(A^2-A-1)=0 := by
    linear_combination ((A-1)^2*he'-(A^2-3)*((A-1)^2-2+(A-1)*z)*he)/2
  by_contra h
  push Not at h
  have hh : A^2-A-1=0 := by
    apply (mul_eq_zero.mp hu).resolve_left
    exact mul_ne_zero (sub_ne_zero.mpr h.1) (pow_ne_zero _ (by intro e; apply h.2; linear_combination e))
  have h₂ := congrArg σ hh
  simp only [map_sub,map_pow,map_one,map_zero,ha] at h₂
  have h₃ : A=1 := by
    linear_combination ((A^2+A-3)*hh-h₂)/2
  rw [h₃] at hh
  norm_num at hh

theorem no_one_pair (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1) (hz : z^n=1)
    (he : (echo a-1-z)*conj (echo a-1-z)=3) : False := by
  have hp := positive hn
  obtain ⟨σ,hs⟩ := powers hp hn.coprime_two_left
  have h := uneven_echo (echo_map hp ha hs) (echo_map hp hz hs)
    (echo_gap (by rw [map_sub,echo_conj,map_one]) (root_unit hp hz) he)
  have ht := h.resolve_right (echo_minus hp hc ha)
  rw [ht,show (2:ℂ)-1=1 by norm_num] at he
  exact no_gap hp hc (cyc n).one_mem (mem_cyc hp hz) (norm_one) (root_unit hp hz) he

theorem double_echo {σ : ℂ ≃+* ℂ} (ha : σ A=A^2-2*B-4)
    (hb : σ B=B^2-2*A^2+4*B+4) (hc : σ C=C^2-2) (he : C=2*A-3) : A=1 ∧ B=-2 := by
  have he' := congrArg σ he
  simp only [map_sub,map_mul,map_ofNat,ha,hc] at he'
  have hu : (A-3)^2+2*B=0 := by linear_combination (he'-(C+2*A-3)*he)/2
  have hu' := congrArg σ hu
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,ha,hb] at hu'
  have hv : 3*(A-1)^3*(3*A-11)=0 := by
    linear_combination 2*hu'-(6*B-7*A^2+18*A+9)*hu
  have hA : A=1 := by
    by_contra h
    have ht := (mul_eq_zero.mp hv).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr h)))
    have ht' := congrArg σ ht
    simp only [map_sub,map_mul,map_ofNat,map_zero,ha] at ht'
    have hh : (56/3:ℂ)=0 := by
      linear_combination ht'+3*hu-(2*A+4/3)*ht
    norm_num at hh
  exact ⟨hA,by rw [hA] at hu; linear_combination hu/2⟩

theorem no_double_pair (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1) (hb : b^n=1)
    (he : (2-a-b)*conj (2-a-b)=3) : False := by
  have hp := positive hn
  obtain ⟨σ,hs⟩ := powers hp hn.coprime_two_left
  have hu := echo_map hp ha hs
  have hv := echo_map hp hb hs
  have hw := echo_map hp (a:=a*conj b) (by rw [mul_pow,ha,←map_pow,hb,map_one,mul_one]) hs
  have hs₁ : σ (echo a+echo b)=(echo a+echo b)^2-2*(echo a*echo b)-4 := by
    rw [map_add,hu,hv]
    ring
  have hs₂ : σ (echo a*echo b)=(echo a*echo b)^2-2*(echo a+echo b)^2+4*(echo a*echo b)+4 := by
    rw [map_mul,hu,hv]
    ring
  have hs₃ : echo (a*conj b)=2*(echo a+echo b)-3 := by
    rw [map_sub,map_sub,map_ofNat] at he
    unfold echo
    rw [map_mul,show conj (conj b)=b from star_star _]
    linear_combination he-unit_conj (root_unit hp ha)-unit_conj (root_unit hp hb)
  obtain ⟨hA,hB⟩ := double_echo hs₁ hs₂ hw hs₃
  have hh : (echo a+1)*(echo b+1)=0 := by linear_combination hA+hB
  rcases mul_eq_zero.mp hh with h|h
  · exact echo_minus hp hc ha (by linear_combination h)
  exact echo_minus hp hc hb (by linear_combination h)

end Six
end Fu

end Directions.BandGap.Lift
