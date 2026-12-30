/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixTrace

/-!
# Short sums of roots of odd order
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

variable {n : ℕ} {a b c d : ℂ}

theorem positive (hn : Odd n) : 0<n := by obtain ⟨k,hk⟩ := hn;omega
theorem never_neg (ha : a^n=1) (hb : b^n=1) (hn : Odd n) : a≠-b := by
  intro h
  rw [h,hn.neg_pow,hb] at ha
  norm_num at ha

theorem pair_determine (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (hs : a+b=c+d) (hne : a≠-b) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h₁ (x y : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) : x*y*conj (x+y)=x+y := by
    rw [map_add]
    linear_combination y*unit_conj hx+x*unit_conj hy
  have h : a*b=c*d := by
    apply mul_right_cancel₀ (show conj (a+b)≠0 from
      (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (mt eq_neg_of_add_eq_zero_left hne))
    rw [h₁ a b ha hb,hs,h₁ c d hc hd]
  have hr : (a-c)*(a-d)=0 := by linear_combination a*hs-h
  rcases mul_eq_zero.mp hr with h|h
  · left
    exact ⟨sub_eq_zero.mp h,by linear_combination hs-h⟩
  right
  exact ⟨sub_eq_zero.mp h,by linear_combination hs-h⟩

theorem two_not_one (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) : a+b≠c := by
  intro he
  obtain ⟨σ,hσ⟩ := powers (positive hn) (Nat.coprime_two_left.mpr hn)
  have ht := congrArg σ he
  rw [map_add,hσ a ha,hσ b hb,hσ c hc] at ht
  apply mul_ne_zero (unit_ne (root_unit (positive hn) ha)) (unit_ne (root_unit (positive hn) hb))
  linear_combination ((a+b+c)*he-ht)/2

theorem three_not_one (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hd : d^n=1) : a+b+c≠d := by
  intro he
  have hp := positive hn
  obtain ⟨σ,hσ⟩ := powers hp (Nat.coprime_two_left.mpr hn)
  have ht := congrArg σ he
  rw [map_add,map_add,hσ a ha,hσ b hb,hσ c hc,hσ d hd] at ht
  have hh : a*b+a*c+b*c=0 := by linear_combination ((a+b+c+d)*he-ht)/2
  have hu := congrArg (conj : ℂ →+* ℂ) he
  rw [map_add,map_add] at hu
  apply mul_ne_zero
    (mul_ne_zero (mul_ne_zero (unit_ne (root_unit hp ha)) (unit_ne (root_unit hp hb)))
      (unit_ne (root_unit hp hc)))
    (show conj d≠0 by simpa only [ne_eq,map_eq_zero] using unit_ne (root_unit hp hd))
  linear_combination hh - a*b*c*hu + b*c*unit_conj (root_unit hp ha) +
    a*c*unit_conj (root_unit hp hb) + a*b*unit_conj (root_unit hp hc)

theorem four_not_zero (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hd : d^n=1) : a+b+c+d ≠ 0 := by
  intro he
  have hp := positive hn
  have ht := pair_determine (root_unit hp ha) (root_unit hp hb)
    (show ‖-c‖=1 by rw [norm_neg];exact root_unit hp hc)
    (show ‖-d‖=1 by rw [norm_neg];exact root_unit hp hd)
    (by linear_combination he) (never_neg ha hb hn)
  rcases ht with h|h
  · exact never_neg ha hc hn h.1
  exact never_neg ha hd hn h.1

end Six
end Fu

end Directions.BandGap.Lift
