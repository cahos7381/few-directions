/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSeven
public import Frontier.Torsion.FuSixFinalThree

/-!
# A six-term criterion for a quotient of cyclotomic sums to be torsion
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

variable {m : ℕ} {r z w : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

/-- The product constraint distinguishes this criterion from an arbitrary
short linear relation. Indices may represent repeated roots. -/
theorem criterion (hm : Odd m) (hr : r^m=1) (hne : r≠1) (hx : ∀ i∈T,(X i)^m=1)
    (hb : Balanced T X r) (he : (∑ i∈T,X i)*conj (∑ i∈T,X i)=(1-r)*conj (1-r)) :
    ((∑ i∈T,X i)/(1-r))^(2*m)=1 := by
  by_contra h
  obtain ⟨p,n,U,Y,⟨d⟩⟩ := (show Bad T X m r from ⟨hm,hr,hne,hx,hb,he,h⟩).layer
  have hh := d.small_prime
  have hp := d.prime
  have h₀ := hp.two_le
  have ho := d.odd_p
  have hs : p=3 ∨ p=5 ∨ p=7 := by
    have h₃ : p≠9 := by intro h₃;subst p;exact (by decide : ¬ Nat.Prime 9) hp
    obtain ⟨k,hk⟩ := ho
    omega
  rcases hs with rfl|rfl|rfl
  · exact d.no_three
  · exact d.no_five
  exact d.no_seven

end Six

open scoped ComplexConjugate
open _root_.Directions.Torsion

variable {m : ℕ} {a b c d e f r z w : ℂ}

theorem six_terms (hm : Odd m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (hd : d^m=1) (he : e^m=1) (hf : f^m=1) (hr : r^m=1) (hne : r≠1)
    (hv : d*e*f=r*(a*b*c)) (hw : ‖w‖=1) (hs : a+b+c+(d+e+f)=w*(1-r)) :
    w^(2*m)=1 := by
  let X : ℕ → ℂ := fun i => match i with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | _ => f
  have hx : ∀ i∈range 6,(X i)^m=1 := by
    intro i hi
    rw [mem_range] at hi
    interval_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf
  have hu : Six.Balanced (range 6) X r := by
    refine Or.inr ⟨card_range _,range 3,range_mono (by decide),card_range _,?_⟩
    norm_num [prod_range_succ,X]
    linear_combination (a*b*c)*hv
  have ht : ∑ i∈range 6,X i=w*(1-r) := by
    norm_num [sum_range_succ,X]
    linear_combination hs
  have hg : (∑ i∈range 6,X i)*conj (∑ i∈range 6,X i)=(1-r)*conj (1-r) := by
    rw [ht,map_mul,mul_mul_mul_comm,unit_conj hw,one_mul]
  have h := Six.criterion hm hr hne hx hu hg
  rwa [ht,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hne))] at h

theorem six_quotient (hm : Odd m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (hd : d^m=1) (he : e^m=1) (hf : f^m=1) (hw : ‖w‖=1) (hne : z≠w)
    (hv : z*(a*b*c)=w*(d*e*f)) (hs : a+b+c+z=-(d+e+f)+w) :
    w^(2*m)=1 ∧ z^m=w^m := by
  have hu : (a*b*c)^m=1 := by rw [mul_pow,mul_pow,ha,hb,hc,mul_one,mul_one]
  have hr : d*e*f=z/w*(a*b*c) := by
    rw [div_mul_eq_mul_div,hv,mul_div_cancel_left₀ _ (unit_ne hw)]
  have hh : (z/w)^m=1 := by
    have h : (d*e*f)^m=1 := by rw [mul_pow,mul_pow,hd,he,hf,mul_one,mul_one]
    rwa [hr,mul_pow,hu,mul_one] at h
  refine ⟨six_terms hm ha hb hc hd he hf hh (mt (div_eq_one_iff_eq (unit_ne hw)).mp hne)
    hr hw ?_,?_⟩
  · rw [mul_sub,mul_one,mul_div_cancel₀ _ (unit_ne hw)]
    linear_combination hs
  exact (div_eq_one_iff_eq (pow_ne_zero m (unit_ne hw))).mp (by rw [←div_pow,hh])

end Fu

end Directions.BandGap.Lift
