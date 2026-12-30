/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixThird

/-!
# Short equal sums in a cyclic group coprime to six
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

variable {n : ℕ} {a b c d e : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem sum_not_unit (hn : 0<n) (hc : Nat.Coprime 3 n) (ha : a^n=1) (hb : b^n=1) :
    ‖a+b‖≠1 := by
  intro he
  have ha' := root_unit hn ha
  have hb' := root_unit hn hb
  apply no_gap hn hc (mem_cyc hn ha) (mem_cyc hn hb) ha' hb'
  have h := unit_conj he
  rw [map_add] at h
  rw [map_sub]
  linear_combination 2*unit_conj ha'+2*unit_conj hb'-h

theorem three_not_zero (hn : 0<n) (hc : Nat.Coprime 3 n)
    (ha : a^n=1) (hb : b^n=1) (hd : c^n=1) : a+b+c≠0 := by
  intro h
  exact sum_not_unit hn hc ha hb
    (by rw [eq_neg_of_add_eq_zero_left h,norm_neg];exact root_unit hn hd)

theorem three_not_two (hn : Odd n) (hc : Nat.Coprime 3 n)
    (ha : a^n=1) (hb : b^n=1) (hu : c^n=1) (hd : d^n=1) (he : e^n=1) :
    a+b+c≠d+e := by
  intro h
  have hp := positive hn
  obtain ⟨σ,hσ⟩ := powers hp hn.coprime_two_left
  have h₂ := congrArg σ h
  simp only [map_add,hσ _ ha,hσ _ hb,hσ _ hu,hσ _ hd,hσ _ he] at h₂
  have ht : a*b+a*c+b*c=d*e := by linear_combination ((a+b+c+d+e)*h-h₂)/2
  have hz : a*b*c*conj (d+e)=d*e := by
    rw [←h,map_add,map_add]
    linear_combination ht + b*c*unit_conj (root_unit hp ha) + a*c*unit_conj (root_unit hp hb)
      + a*b*unit_conj (root_unit hp hu)
  have hz' := congrArg norm hz
  simp only [norm_mul,norm_conj,root_unit hp ha,root_unit hp hb,root_unit hp hu,
    root_unit hp hd,root_unit hp he,one_mul] at hz'
  exact sum_not_unit hp hc hd he hz'

theorem four_not_one (hn : Odd n) (hc : Nat.Coprime 3 n)
    (ha : a^n=1) (hb : b^n=1) (hu : c^n=1) (hd : d^n=1) (he : e^n=1) :
    a+b+c+d≠e := by
  intro h
  have hp := positive hn
  obtain ⟨σ,hσ⟩ := powers hp hn.coprime_two_left
  have h₂ := congrArg σ h
  simp only [map_add,hσ _ ha,hσ _ hb,hσ _ hu,hσ _ hd,hσ _ he] at h₂
  have ht : a*b+a*c+a*d+b*c+b*d+c*d=0 := by linear_combination ((a+b+c+d+e)*h-h₂)/2
  have hz : a*b*c*d*conj e=a*b*c+a*b*d+a*c*d+b*c*d := by
    rw [←h,map_add,map_add,map_add]
    linear_combination b*c*d*unit_conj (root_unit hp ha) + a*c*d*unit_conj (root_unit hp hb) +
      a*b*d*unit_conj (root_unit hp hu) + a*b*c*unit_conj (root_unit hp hd)
  have hh : (a-e)*(b-e)*(c-e)*(d-e)=0 := by
    linear_combination -e^3*h+e^2*ht+e*hz-a*b*c*d*unit_conj (root_unit hp he)
  simp only [mul_eq_zero,sub_eq_zero] at hh
  rcases hh with ((h'|h')|h')|h'
  · apply three_not_zero hp hc hb hu hd
    linear_combination h-h'
  · apply three_not_zero hp hc ha hu hd
    linear_combination h-h'
  · apply three_not_zero hp hc ha hb hd
    linear_combination h-h'
  apply three_not_zero hp hc ha hb hu
  linear_combination h-h'

theorem no_short (hn : Odd n) (hc : Nat.Coprime 3 n)
    (hx : ∀ i∈T,(X i)^n=1) (ht : T.card≤3)
    (he : (∑ i∈T,X i)*conj (∑ i∈T,X i)=3) : False := by
  have hp := positive hn
  rcases show T.card=0 ∨ T.card=1 ∨ T.card=2 ∨ T.card=3 by omega with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty] at he
    norm_num at he
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton,unit_conj (root_unit hp (hx i (by simp)))] at he
    norm_num at he
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
    rw [sum_insert (by simpa using hij),sum_singleton] at he
    have ha := hx i (by simp)
    have hb := hx j (by simp)
    exact no_gap hp hc (mem_cyc hp ha) ((cyc n).neg_mem (mem_cyc hp hb))
      (root_unit hp ha) (by rw [norm_neg];exact root_unit hp hb) (by rwa [sub_neg_eq_add])
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h
  exact no_triad hn hc (hx i (by simp)) (hx j (by simp)) (hx k (by simp))
    (by simpa [hij,hik,hjk,add_assoc] using he)

end Six
end Fu

end Directions.BandGap.Lift
