/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixOdd
public import Frontier.Torsion.FuSixBase

/-!
# No sums of at most three third-free roots have squared norm three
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

variable {n : ℕ} {a b c z : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem forbid_cube (hn : 0<n) (hc : Nat.Coprime 3 n) (hz : z∈cyc n)
    (he : z^2+z+1=0) : False := by
  have ht : z^3=1 := by linear_combination (z-1)*he
  have hw := torsion_order hn hz (by decide) ht
  have h := coprime_one ((by decide : Nat.Coprime 3 2).mul_right hc) ht hw
  rw [h] at he
  norm_num at he

theorem nontrivial (hn : 0<n) (hc : Nat.Coprime 3 n) (hz : z∈cyc n)
    (hz' : ‖z‖=1) (he : (1-z)*(1-conj z)=3) : False := by
  apply forbid_cube hn hc hz
  linear_combination -z*he + (z-1)*unit_conj hz'

theorem no_gap (hn : 0<n) (hc : Nat.Coprime 3 n) (ha : a∈cyc n) (hb : b∈cyc n)
    (hu : ‖a‖=1) (hv : ‖b‖=1) (he : (a-b)*conj (a-b)=3) : False := by
  rw [map_sub] at he
  apply nontrivial hn hc ((cyc n).div_mem hb ha) (by rw [norm_div,hv,hu,div_one])
  rw [map_div₀]
  have hn₁ := unit_ne hu
  have hn₂ : conj a≠0 := by simpa only [ne_eq,map_eq_zero] using hn₁
  field_simp
  linear_combination he - 3*unit_conj hu

theorem no_triad (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1) (hb : b^n=1)
    (hd : c^n=1) (he : (a+b+c)*conj (a+b+c)=3) : False := by
  have hp := positive hn
  let A := a+b+c
  let B := a*b+a*c+b*c
  let P := a*b*c
  have hA : A∈cyc n :=
    (cyc n).add_mem ((cyc n).add_mem (mem_cyc hp ha) (mem_cyc hp hb)) (mem_cyc hp hd)
  have hP : P∈cyc n :=
    (cyc n).mul_mem ((cyc n).mul_mem (mem_cyc hp ha) (mem_cyc hp hb)) (mem_cyc hp hd)
  have hnP : P≠0 := mul_ne_zero (mul_ne_zero (unit_ne (root_unit hp ha))
    (unit_ne (root_unit hp hb))) (unit_ne (root_unit hp hd))
  have h : A*B=3*P := by
    rw [map_add,map_add] at he
    unfold A B P
    linear_combination a*b*c*he - (a+b+c)*(b*c*unit_conj (root_unit hp ha) +
      a*c*unit_conj (root_unit hp hb) + a*b*unit_conj (root_unit hp hd))
  obtain ⟨σ,hσ⟩ := powers hp hn.coprime_two_left
  have h₂ : (A^2-2*B)*(B^2-2*A*P)=3*P^2 := by
    have hA' : σ A=A^2-2*B := by
      unfold A B
      rw [map_add,map_add,hσ a ha,hσ b hb,hσ c hd]
      ring
    have hB' : σ B=B^2-2*A*P := by
      unfold A B P
      simp only [map_add,map_mul,hσ a ha,hσ b hb,hσ c hd]
      ring
    have hP' : σ P=P^2 := by
      unfold P
      rw [map_mul,map_mul,hσ a ha,hσ b hb,hσ c hd,mul_pow,mul_pow]
    rw [←hA',←hB',←hP',←map_mul,h,map_mul,map_ofNat]
  have hh : A^3*P+B^3=9*P^2 := by
    linear_combination ((A*B+7*P)*h-h₂)/2
  have h₃ : A^6-9*A^3*P+27*P^2=0 := by
    apply mul_left_cancel₀ hnP
    linear_combination A^3*hh - ((A*B)^2+3*P*(A*B)+9*P^2)*h
  apply forbid_cube hp hc (z:=(A^3/P-6)/3)
    ((cyc n).div_mem ((cyc n).sub_mem ((cyc n).div_mem (pow_mem hA 3) hP) (by simp)) (by simp))
  field_simp
  linear_combination h₃

end Six
end Fu

end Directions.BandGap.Lift
