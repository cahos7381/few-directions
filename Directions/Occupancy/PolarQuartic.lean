module

public import Directions.Occupancy.PolarConjugate

/-!
# Quadratic and quartic bounds for a pencil through a noncentral point

The conjugation method follows the elementary approach of David Hubbard,
arXiv:2410.17412. Here a non-diametral chord has a unique partner and
all intersection estimates follow by eliminating that partner.

-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Polynomial

variable {h : ℕ} {p x y A B s t : ℂ} {S : Finset ℂ}

theorem off (hp : ‖p‖ ≠ 1) : p*conj p ≠ 1 := by
  intro e
  have h := congrArg norm e
  rw [norm_mul,norm_conj,norm_one] at h
  apply hp
  nlinarith [norm_nonneg p]

theorem chord_y (hc : Through p x y) : y*(1-x*conj p) = p-x := by
  unfold Through at hc
  linear_combination -hc

theorem quadratic_case (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hs : s ≠ 0)
    (hT : t*t = 1) (hS : S ⊆ hits h p) (hc : 2 < S.card)
    (he : ∀ x ∈ S, A+(s*x)*(t*partner p x)*B = s*x + t*partner p x) :
    s = t ∧ A = t*p ∧ B = t*conj p := by
  let c₂ := s*conj p-s*t*B
  let c₁ := -A*conj p-s+s*t*B*p+t
  let c₀ := A-t*p
  have h (x) (hx : x ∈ S) : c₂*x^2+c₁*x+c₀ = 0 := by
    unfold c₂ c₁ c₀
    linear_combination (1-x*conj p)*(he x hx) -
      (s*t*B*x-t)*chord_y (hit_chord hh ho (hS hx))
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  obtain ⟨h₂,h₁,h₀⟩ := Grid.quadratic_vanish hxy hxz hyz (h x hx) (h y hy) (h z hz)
  unfold c₂ at h₂
  unfold c₁ at h₁
  unfold c₀ at h₀
  have hb : conj p = t*B := by
    apply mul_left_cancel₀ hs
    linear_combination h₂
  refine ⟨?_,sub_eq_zero.mp h₀,by rw [hb,←mul_assoc,hT,one_mul]⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-t)*(p*conj p-1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr (off ho))
  linear_combination h₁ + p*h₂ + conj p*h₀

theorem quartic_le {a b c d e : ℂ}
    (hn : ¬(a = 0 ∧ b = 0))
    (he : ∀ x ∈ S, a*x^4+b*x^3+c*x^2+d*x+e = 0) : S.card ≤ 4 := by
  by_contra! hv
  let F : ℂ[X] := C a*X^4+C b*X^3+C c*X^2+C d*X^1+C e
  have hd : F.natDegree ≤ 4 := by
    unfold F
    repeat' apply natDegree_add_le_of_degree_le
    all_goals first
      | exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
      | simp only [natDegree_C,Nat.zero_le]
  have hF : F = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _ (hd.trans_lt hv)
    intro x hx
    simpa only [F,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_one] using he x hx
  have h4 := congrArg (fun P : ℂ[X] => P.coeff 4) hF
  have h3 := congrArg (fun P : ℂ[X] => P.coeff 3) hF
  apply hn
  constructor
  · simpa [F,coeff_C_mul_X_pow,coeff_C] using h4
  simpa [F,coeff_C_mul_X_pow,coeff_C] using h3

theorem quartic_case (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hs : s ≠ 0)
    (hS : S ⊆ hits h p)
    (he : ∀ x ∈ S, A+(s*x^2)*(t*(partner p x)^2)*B = s*x^2 + t*(partner p x)^2) :
    S.card ≤ 4 := by
  apply quartic_le (a := s*t*B-s*(conj p)^2) (b := 2*s*conj p-2*s*t*B*p)
    (c := A*(conj p)^2-s+s*t*B*p^2-t) (d := -2*A*conj p+2*t*p) (e := A-t*p^2)
  · rintro ⟨h₁,h₂⟩
    have hn : conj p ≠ 0 := by simpa using hp
    apply mul_ne_zero (mul_ne_zero hs hn) (sub_ne_zero.mpr (off ho))
    linear_combination -p*h₁-h₂/2
  intro x hx
  let y := partner p x
  have hm : y*(1-x*conj p) = p-x := chord_y (hit_chord hh ho (hS hx))
  have h₀ : A + s*x^2*(t*y^2)*B = s*x^2 + t*y^2 := he x hx
  linear_combination (1-x*conj p)^2*h₀ -
    (s*t*B*x^2-t)*(y*(1-x*conj p)+(p-x))*hm

end Polar

end Directions
