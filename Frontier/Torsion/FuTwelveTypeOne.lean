/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTypeTwo

/-!
# The first candidate also forces collision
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

set_option maxHeartbeats 600000 in
theorem cross_one (hw : IsPrimitiveRoot ω 3) (hx : x≠0) (hs : σ x=x^2) (hσ : σ ω=ω^2)
    (ht : Test σ (((1+ω)*x^2-1)/x)
      ((-x^4-ω*x^2+ω+1)/x^2) (((1+ω)*x^4-x^2-ω)/x^2) ((-ω*x^2+ω+1)/x) ω) :
    (x^6-1)*(x^2-ω)*(x^4+ω^2)*(x^4+3*ω*x^2+ω^2)=0 := by
  have hh := cube_sum hw
  have h := ht.rescaled
    (x:=x^2) (y:=x^2) (X:=x^3) (Y:=x^3)
    (p:=(3-ω)*x^4+(4*ω+2)*x^2-3*ω-4) (q:=(ω+4)*x^4+(2*ω-2)*x^2-4*ω-3)
    (r:=ω*x^6+(-ω-2)*x^4+(-ω+1)*x^2+ω)
    (s:=ω*x^6+(-2*ω-1)*x^4+(ω+2)*x^2+ω)
    (by field_simp;linear_combination (-3*x^4-2*x^2+5)*hh)
    (by field_simp;linear_combination x^4*hh)
    (by field_simp;linear_combination (x^6-x^2)*hh)
    (by field_simp;linear_combination (-2*x^2+1)*hh)
    rfl
  simp only [map_pow,map_sub,map_add,map_mul,map_neg,map_ofNat,map_one,hs,hσ] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
  linear_combination h+(2*ω*x^16-x^16-2*ω*x^14-5*ω*x^12+2*x^12+ω^2*x^10-2*ω*x^10+
    7*x^10-2*ω^3*x^8+4*ω^2*x^8+3*ω*x^8-ω^4*x^6+2*ω^3*x^6-ω^2*x^6+6*ω*x^6-
    6*x^6-ω^2*x^4-3*ω*x^4-2*x^4+2*ω^3*x^2-4*ω^2*x^2+ω^4-2*ω^3+ω^2)*hh

theorem cross_one_small (hw : IsPrimitiveRoot ω 3) (hm : Odd m) (hp : ω^m=1)
    (hx : x^m=1) (hs : Shift m σ)
    (ht : (x^6-1)*(x^2-ω)*(x^4+ω^2)*(x^4+3*ω*x^2+ω^2)=0) :
    x^3=1 := by
  rcases mul_eq_zero.mp ht with h|h
  · rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact halve_power hm hx 3 (sub_eq_zero.mp h)
      have h₁ : x^6=1 := by rw [show 6=2*3 by decide,pow_mul,sub_eq_zero.mp h,hw.pow_eq_one]
      exact halve_power hm hx 3 h₁
    exact (never_neg (a:=x^4) (b:=ω^2) (by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow])
      (by rw [←pow_mul,mul_comm,pow_mul,hp,one_pow]) hm (eq_neg_of_add_eq_zero_left h)).elim
  have h' := congrArg σ h
  simp only [map_add,map_mul,map_pow,map_zero,map_ofNat,hs _ hx,hs _ hp] at h'
  apply False.elim
  apply mul_ne_zero (mul_ne_zero (by norm_num : (10:ℂ)≠0)
    (pow_ne_zero 2 (cube_nonzero hw))) (pow_ne_zero 4 (unit_ne (root_unit (positive hm) hx)))
  linear_combination h'-(x^4-3*ω*x^2+ω^2)*h

theorem Column.no_type_one (d : Column m F U e f) (hw : IsPrimitiveRoot ω 3)
    (hp : ω^m=1) (hx : x^m=1) (ht : typeI U (duo e f) ω x) : False := by
  obtain ⟨hU,hV⟩ := ht
  obtain ⟨σ,hs⟩ := powers d.pos d.odd.coprime_two_left
  have hu := hs _ hx
  have hv := hs _ hp
  have hn := unit_ne (root_unit d.pos hx)
  have h₁ := cube_sum hw
  have h₂ := hw.pow_eq_one
  have h : x^3=1 := by
    apply cross_one_small hw d.odd hp hx hs
    apply cross_one hw hn hu hv
    apply d.formula (E:=(x^2+ω)/x) hs hU hV
    · field_simp
      linear_combination h₁
    · field_simp
    · rw [mul_div_cancel₀ _ hn]
    · simp only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,hu,hv]
      field_simp
      ring
    · field_simp
      linear_combination (x^2+1)*h₁
    field_simp
    linear_combination (x^2+1)*h₁
  apply d.noncube hU h
  · rw [div_pow,h₂,h,div_one]
  · rw [mul_pow,h₂,h,mul_one]
  rw [div_pow,h,div_one,←pow_mul,mul_comm (2:ℕ),pow_mul,h₂,one_pow]

theorem Column.survivor (d : Column m F U e f) :
    ∃ ω x, IsPrimitiveRoot ω 3 ∧ ω^m=1 ∧ x^m=1 ∧ typeIII U (duo e f) ω x := by
  obtain ⟨ω,x,hw,hp,hx,h⟩ := d.typed
  rcases h with h|h|h
  · exact (d.no_type_one hw hp hx h).elim
  · exact (d.no_type_two hw hx h).elim
  exact ⟨ω,x,hw,hp,hx,h⟩

end Panel
end Fu

end Directions.BandGap.Lift
