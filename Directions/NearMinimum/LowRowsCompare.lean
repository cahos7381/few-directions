module

public import Directions.NearMinimum.LowRowsQuartic

/-!
# Comparing a quartic against four distinct roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

open Polynomial

theorem cubic_vanish {b c d e : ℂ} (hs : S.card=4)
    (h : ∀ z∈S, b*z^3+c*z^2+d*z+e=0) : b=0 ∧ d=0 ∧ e=0 := by
  let F : ℂ[X] := C b*X^3+C c*X^2+C d*X^1+C e
  have hd : F.natDegree≤3 := by unfold F;compute_degree
  have hF : F=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _ (hd.trans_lt (by omega))
    intro z hz
    simpa only [F,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_one] using h z hz
  have h₃ := congrArg (fun P : ℂ[X] => P.coeff 3) hF
  have h₁ := congrArg (fun P : ℂ[X] => P.coeff 1) hF
  have h₀ := congrArg (fun P : ℂ[X] => P.coeff 0) hF
  simpa [F,coeff_C_mul_X_pow,coeff_C] using And.intro h₃ (And.intro h₁ h₀)

def total (S : Finset ℂ) := ∑ z∈S, z
def detSet (S : Finset ℂ) := ∏ z∈S, z

theorem conjugate_sum {a b c d : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hd : ‖d‖=1) :
    (a*(b*(c*d)))*conj (a+(b+(c+d)))=a*b*c+a*b*d+a*c*d+b*c*d := by
  simp only [map_add]
  linear_combination b*c*d*unit_conj ha+a*c*d*unit_conj hb+a*b*d*unit_conj hc+a*b*c*unit_conj hd

theorem compare_four {a b c d e : ℂ} (hs : S.card=4) (hu : ∀ z∈S, ‖z‖=1)
    (hq : ∀ z∈S, quadAt a b c d e z) :
    b=-(a*total S) ∧ d=-(a*(detSet S*conj (total S))) ∧ e=a*detSet S := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,he⟩ := card_eq_four.mp hs
  let M := x*y+x*z+x*w+y*z+y*w+z*w
  have h₁ : total S=x+(y+(z+w)) := by simp [total,he,hxy,hxz,hxw,hyz,hyw,hzw]
  have h₂ : detSet S=x*(y*(z*w)) := by simp [detSet,he,hxy,hxz,hxw,hyz,hyw,hzw]
  have h₃ : detSet S*conj (total S)=x*y*z+x*y*w+x*z*w+y*z*w := by
    rw [h₁,h₂]
    exact conjugate_sum (hu x (by simp [he])) (hu y (by simp [he])) (hu z (by simp [he]))
      (hu w (by simp [he]))
  have hf (u) (hm : u∈S) : (b+a*total S)*u^3+(c-a*M)*u^2+
      (d+a*(detSet S*conj (total S)))*u+(e-a*detSet S)=0 := by
    have he' : (u-x)*(u-y)*(u-z)*(u-w)=0 := by
      simp only [he,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> simp
    have hr := hq u hm
    unfold quadAt at hr
    rw [h₃,h₁,h₂]
    unfold M
    linear_combination hr-a*he'
  obtain ⟨h₄,h₅,h₆⟩ := cubic_vanish hs hf
  exact ⟨eq_neg_of_add_eq_zero_left h₄,eq_neg_of_add_eq_zero_left h₅,sub_eq_zero.mp h₆⟩

end CompleteViews.Floor

end Directions
