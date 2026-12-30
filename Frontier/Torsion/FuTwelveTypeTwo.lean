/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveFormula

/-!
# The second candidate forces collision among the four distinct entries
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

variable {m : ℕ} {U : Finset ℂ} {e f ω x : ℂ} {F : Form} {σ : ℂ ≃+* ℂ}

theorem halve_power (hm : Odd m) (hx : x^m=1) (k : ℕ) (hp : x^(2*k)=1) : x^k=1 := by
  apply coprime_one hm.coprime_two_left
  · rw [←pow_mul,mul_comm,hp]
  rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]

theorem cross_two (hx : x≠0) (hs : σ x=x^2)
    (ht : Test σ ((x^6+x^4-1)/x^3)
      ((x^10+x^8-x^6-x^4-x^2+1)/(2*x^6))
      ((x^10-x^8-x^6-x^4+x^2+1)/(2*x^6))
      ((-x^6+x^2+1)/x^5) (1/x^2)) :
    x^48=1 := by
  have h := ht.rescaled
    (x:=x^10) (y:=x^6) (X:=2*x^9) (Y:=2*x^11)
    (p:=-x^12+2*x^10-x^4+1) (q:=x^12-x^8+2*x^2-1)
    (r:=x^16-2*x^12-x^10+x^8+x^6-x^2-1)
    (s:=-x^16-x^14+x^10+x^8-x^6-2*x^4+1)
    (by field_simp;ring) (by field_simp;ring) (by field_simp;ring) (by field_simp;ring)
    (by simp only [map_pow,map_mul,map_ofNat,hs];ring)
  simp only [map_pow,map_sub,map_add,map_mul,map_neg,map_ofNat,map_one,hs] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) (pow_ne_zero 2 hx))
  linear_combination (x^8+1)*h

theorem Column.no_type_two (d : Column m F U e f) (hw : IsPrimitiveRoot ω 3)
    (hx : x^m=1) (ht : typeII U (duo e f) ω x) : False := by
  obtain ⟨hU,hV⟩ := ht
  obtain ⟨σ,hs⟩ := powers d.pos d.odd.coprime_two_left
  have hu := hs _ hx
  have hn := unit_ne (root_unit d.pos hx)
  have h₁ := cube_sum hw
  have h₂ := hw.pow_eq_one
  have h : x^48=1 := by
    apply cross_two hn hu
    apply d.formula (E:=-1/x) hs hU hV
    · field_simp
      linear_combination h₁
    · field_simp
      linear_combination h₁
    · field_simp
      exact h₂
    · simp only [map_div₀,map_sub,map_add,map_pow,map_one,hu]
      field_simp
      ring
    · field_simp
      ring
    field_simp
    ring
  have hh := halve_power d.odd hx 3 (halve_power d.odd hx 6
    (halve_power d.odd hx 12 (halve_power d.odd hx 24 h)))
  apply d.noncube hU hh
  · rw [hh,one_pow]
  · rw [hh,div_one,h₂]
  rw [hh,div_one,←pow_mul,mul_comm (2:ℕ),pow_mul,h₂,one_pow]

end Panel
end Fu

end Directions.BandGap.Lift
