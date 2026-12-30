/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTrace

/-!
# Trace roots with multiplicities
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

open Polynomial
variable {M N : Multiset ℂ} {m : ℕ} {a b c d e f x y : ℂ}

def traceProd (M : Multiset ℂ) (y : ℂ) : ℂ := (M.map fun x => y-echo x).prod
def tracePoly (M : Multiset ℂ) : ℂ[X] := (M.map fun x => X-C (echo x)).prod

theorem eval_trace (M : Multiset ℂ) (y : ℂ) : eval y (tracePoly M)=traceProd M y := by
  simp [tracePoly,traceProd,eval_multiset_prod,Multiset.map_map]

theorem trace_cons (a : ℂ) (M : Multiset ℂ) (y : ℂ) :
    traceProd (a ::ₘ M) y=(y-echo a)*traceProd M y := by
  simp [traceProd]

theorem trace_pick (h : traceProd M y=0) : ∃ a N, M=a ::ₘ N ∧ echo a=y := by
  obtain ⟨a,ha,hz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem ha
  exact ⟨a,N,rfl,(sub_eq_zero.mp hz).symm⟩

theorem trace_zero (h : a∈M) : traceProd M (echo a)=0 := by
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem h
  rw [trace_cons,sub_self,zero_mul]

theorem echo_iff (ha : ‖a‖=1) (hb : ‖b‖=1) : echo a=echo b ↔ a=b ∨ a=conj b := by
  constructor
  · intro h
    unfold echo at h
    have he : (a-b)*(a-conj b)=0 := by
      linear_combination a*h-unit_conj ha+unit_conj hb
    simpa only [mul_eq_zero,sub_eq_zero] using he
  rintro (rfl|rfl)
  · rfl
  exact (by rw [echo,echo,starRingEnd_self_apply,add_comm])

theorem trace_four_two (hm : Odd m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (hd : d^m=1) (he : e^m=1) (hf : f^m=1)
    (hs : (a+b+c+d+e+f)+conj (a+b+c+d+e+f)=0)
    (hM : M=a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ f ::ₘ 0) :
    (∃ A B : ℂ, ∀ y, traceProd M y=(triple y)^2-A*triple y+B) ∨
    (∀ y, traceProd M y=(triple y)^2-y-2) := by
  have hp := positive hm
  obtain ⟨σ,hσ⟩ := powers hp hm.coprime_two_left
  have hz : echo a+echo b+echo c+echo d+echo e+echo f=0 := by
    simp only [map_add] at hs
    unfold echo
    linear_combination hs
  have h : ∀ y, traceProd M y=sext (echo a) (echo b) (echo c) (echo d) (echo e) (echo f) y :=
    fun y => by simp [hM,traceProd,sext,mul_assoc]
  simp only [h]
  exact trace_polynomial (echo_map hp ha hσ) (echo_map hp hb hσ) (echo_map hp hc hσ)
    (echo_map hp hd hσ) (echo_map hp he hσ) (echo_map hp hf hσ) hz

theorem pair_pick (h₀ : a≠b) (ha : traceProd M a=0) (hb : traceProd M b=0) :
    ∃ x y N, M=x ::ₘ y ::ₘ N ∧ echo x=a ∧ echo y=b := by
  obtain ⟨x,N,rfl,hx⟩ := trace_pick ha
  rw [trace_cons,hx] at hb
  obtain ⟨y,W,rfl,hy⟩ := trace_pick ((mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (Ne.symm h₀)))
  exact ⟨x,y,W,rfl,hx,hy⟩

theorem trace_remainder (h : ∀ y, traceProd (a ::ₘ b ::ₘ N) y=
    (y-echo a)*(y-echo b)*((y-2)*(y^3+y^2-2*y-1))) :
    ∀ y, traceProd N y=(y-2)*(y^3+y^2-2*y-1) := by
  have he : (X-C (echo a))*(X-C (echo b))*tracePoly N=
      (X-C (echo a))*(X-C (echo b))*((X-2)*(X^3+X^2-2*X-1)) := by
    apply Polynomial.funext
    intro y
    simpa [trace_cons,eval_trace,mul_assoc] using h y
  have ht := mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) he
  intro y
  rw [←eval_trace,ht]
  simp

end Panel
end Fu

end Directions.BandGap.Lift
