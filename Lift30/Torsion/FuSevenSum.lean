/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuGalois

/-!
# Seven odd-order roots summing to one include one
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Power sums of orders one, two and four, together with conjugation,
pin a root of the seventh-degree polynomial. The letters A through D
and E through G are elementary symmetric functions of four and three
entries respectively. -/
theorem seven_polynomial (A B C D E F G : ℂ)
    (h₁ : A + E = 1)
    (h₂ : A^2 - 2*B + (E^2 - 2*F) = 1)
    (h₄ : A^4-4*A^2*B+2*B^2+4*A*C-4*D + (E^4-4*E^2*F+2*F^2+4*E*G) = 1)
    (ha : D * conj A = C) (hb : D * conj B = B)
    (he : G * conj E = F) (hf : G * conj F = E) :
    (1-A+B-C+D)*(1-E+F-G) = 0 := by
  have hpair : B + A*E + F = 0 := by
    linear_combination ((A+E+1)*h₁-h₂)/2
  have hc₁ := congrArg (conj : ℂ → ℂ) h₁
  have hc₂ := congrArg (conj : ℂ → ℂ) hpair
  simp only [map_add,map_mul,map_one,map_zero] at hc₁ hc₂
  have h₆ : D*F+C*G = D*G := by
    linear_combination D*G*hc₁ - G*ha - D*he
  have h₅ : D*E+C*F+B*G = 0 := by
    linear_combination D*G*hc₂ - G*hb - G*conj E*ha - C*he - D*hf
  have h₃ : C+B*E+A*F+G = D+C*E+B*F+A*G := by
    have hE : E = 1-A := by linear_combination h₁
    have hF : F = -(B+A*E) := by linear_combination hpair
    rw [hF,hE] at h₄ ⊢
    linear_combination h₄/4
  linear_combination -h₁+hpair-h₃-h₅+h₆

theorem symmetric_four (a b c d : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    a*b*c*d * conj (a+b+c+d) = a*b*c+a*b*d+a*c*d+b*c*d ∧
    a*b*c*d * conj (a*b+a*c+a*d+b*c+b*d+c*d) = a*b+a*c+a*d+b*c+b*d+c*d := by
  simp only [map_add,map_mul]
  constructor
  · linear_combination b*c*d*unit_conj ha+a*c*d*unit_conj hb+
      a*b*d*unit_conj hc+a*b*c*unit_conj hd
  have hh (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      x*y*(conj x*conj y) = 1 := by
    rw [← map_mul]
    exact unit_conj (by rw [norm_mul,hx,hy,mul_one])
  linear_combination c*d*hh a b ha hb + b*d*hh a c ha hc + b*c*hh a d ha hd +
    a*d*hh b c hb hc + a*c*hh b d hb hd + a*b*hh c d hc hd

theorem symmetric_three (e f g : ℂ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    e*f*g * conj (e+f+g) = e*f+e*g+f*g ∧ e*f*g * conj (e*f+e*g+f*g) = e+f+g := by
  have h₁ : e*f*g * conj (e+f+g) = e*f+e*g+f*g := by
    rw [map_add,map_add]
    linear_combination f*g*unit_conj he+e*g*unit_conj hf+e*f*unit_conj hg
  refine ⟨h₁,?_⟩
  rw [← h₁,map_mul,← mul_assoc,unit_conj (by rw [norm_mul,norm_mul,he,hf,hg,one_mul,one_mul]),
    one_mul]
  simp

set_option maxHeartbeats 1300000 in
theorem seven_moments (a b c d e f g : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (h₁ : a+b+c+d+(e+f+g) = 1)
    (h₂ : a^2+b^2+c^2+d^2+(e^2+f^2+g^2) = 1)
    (h₄ : a^4+b^4+c^4+d^4+(e^4+f^4+g^4) = 1) :
    a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ e = 1 ∨ f = 1 ∨ g = 1 := by
  obtain ⟨hA,hB⟩ := symmetric_four a b c d ha hb hc hd
  obtain ⟨hE,hF⟩ := symmetric_three e f g he hf hg
  have ht := seven_polynomial _ _ _ _ _ _ _ h₁ (by linear_combination h₂)
    (by linear_combination h₄) hA hB hE hF
  have hz : (1-a)*(1-b)*(1-c)*(1-d)*((1-e)*(1-f)*(1-g)) = 0 := by
    linear_combination ht
  simpa only [mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℂ)),or_assoc] using hz

theorem seven_odd {m : ℕ} (hm : Odd m) {a b c d e f g : ℂ}
    (ha : a^m = 1) (hb : b^m = 1) (hc : c^m = 1) (hd : d^m = 1)
    (he : e^m = 1) (hf : f^m = 1) (hg : g^m = 1) (hs : a+b+c+d+(e+f+g) = 1) :
    a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ e = 1 ∨ f = 1 ∨ g = 1 := by
  have h : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  obtain ⟨σ,hσ⟩ := power_galois h (Nat.coprime_two_left.mpr hm)
  have ht {x : ℂ} (hx : x^m = 1) : σ x = x^2 := hσ _ ((mem_roots h).mpr hx)
  have hu {x : ℂ} (hx : x^m = 1) := roots_unit h ((mem_roots h).mpr hx)
  have h₂ := congrArg σ hs
  simp only [map_add,map_one,ht ha,ht hb,ht hc,ht hd,ht he,ht hf,ht hg] at h₂
  have h₄ := congrArg σ h₂
  simp only [map_add,map_one,map_pow,ht ha,ht hb,ht hc,ht hd,ht he,ht hf,ht hg,← pow_mul] at h₄
  exact seven_moments _ _ _ _ _ _ _ (hu ha) (hu hb) (hu hc) (hu hd) (hu he) (hu hf) (hu hg)
    hs h₂ h₄

end Directions.BandGap.Lift.Fu
