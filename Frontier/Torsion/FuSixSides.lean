/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSlices

/-!
# Pairs split by the distinguished half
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

variable {n j : ℕ} {r : ℂ} {ι : Type*} {T A U : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X 3 n r)

theorem partial_two (hu : U⊆d.block j) (hc : U.card=2) :
    ∃ a b : ℂ, a^n=1 ∧ b^n=1 ∧ (∑ i∈U,d.coeff i)=a+b ∧ (∏ i∈U,d.coeff i)=a*b := by
  obtain ⟨i,k,hik,rfl⟩ := card_eq_two.mp hc
  exact ⟨_,_,d.root_of_mem (hu (show i∈({i,k}:Finset ι) by simp)),
    d.root_of_mem (hu (show k∈({i,k}:Finset ι) by simp)),
    by rw [sum_insert (by simpa using hik),sum_singleton],
    by rw [prod_insert (by simpa using hik),prod_singleton]⟩

theorem split_two (hc : (d.block j).card=2) (hv : (A∩d.block j).card=1) :
    ∃ a b : ℂ, a^n=1 ∧ b^n=1 ∧ d.sums j=a+b ∧ d.full j=a*b ∧ d.part A j=a := by
  have hs : A∩d.block j⊆d.block j := inter_subset_right
  have h : (d.block j\(A∩d.block j)).card=1 := by rw [card_sdiff_of_subset hs,hc,hv]
  obtain ⟨i,hi⟩ := card_eq_one.mp hv
  obtain ⟨k,hk⟩ := card_eq_one.mp h
  have hu : i∈d.block j := hs (by rw [hi];simp)
  have hw : k∈d.block j := sdiff_subset (t:=A∩d.block j) (by rw [hk];simp)
  refine ⟨_,_,d.root_of_mem hu,d.root_of_mem hw,?_,?_,?_⟩
  · rw [Digits.sums,←sum_sdiff hs,hk,hi,sum_singleton,sum_singleton,add_comm]
  · rw [full,←prod_sdiff hs,hk,hi,prod_singleton,prod_singleton,mul_comm]
  rw [part,hi,prod_singleton]

theorem split_four (hc : (d.block j).card=4) (hv : (A∩d.block j).card=2) :
    ∃ a b c e : ℂ, a^n=1 ∧ b^n=1 ∧ c^n=1 ∧ e^n=1 ∧ d.sums j=a+b+(c+e) ∧
      d.full j=a*b*(c*e) ∧ d.part A j=a*b := by
  have hs : A∩d.block j⊆d.block j := inter_subset_right
  have h : (d.block j\(A∩d.block j)).card=2 := by rw [card_sdiff_of_subset hs,hc,hv]
  obtain ⟨a,b,ha,hb,hs₁,hp₁⟩ := d.partial_two hs hv
  obtain ⟨c,e,hc',he,hs₂,hp₂⟩ := d.partial_two sdiff_subset h
  refine ⟨a,b,c,e,ha,hb,hc',he,?_,?_,hp₁⟩
  · rw [Digits.sums,←sum_sdiff hs,hs₁,hs₂,add_comm]
  rw [full,←prod_sdiff hs,hp₁,hp₂,mul_comm]

include d in
theorem nz {a : ℂ} (h : a^n=1) : a≠0 := unit_ne (root_unit d.pos h)

theorem no_four_side (ha : A⊆T) (hc : A.card=3)
    (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2)
    (h₀ : (d.block 0).card=4) (h₁ : (d.block 1).card=1) (h₂ : (d.block 2).card=1) :
    False := by
  have hu : (A∩d.block 1).card≤1 := (card_le_card inter_subset_right).trans h₁.le
  have hv : (A∩d.block 2).card≤1 := (card_le_card inter_subset_right).trans h₂.le
  obtain ⟨h₃,h₄,h₅⟩ : (A∩d.block 0).card=2 ∧ (A∩d.block 1).card=1 ∧
      (A∩d.block 2).card=0 := by
    have := d.choice ha hc hb (h₁.trans h₂.symm)
    omega
  obtain ⟨a,b,c,e,ha',hb',hc',_,hs,hp,hq⟩ := d.split_four h₀ h₃
  have hh := d.prod_balance ha hb
  rw [d.part_all (h₄.trans h₁.symm),d.part_zero h₅,hp,hq,d.full_one h₁,d.full_one h₂,
    ←d.equal_third] at hh
  have hz := d.singleton_power h₁
  have he := d.at_three
  rw [hs] at he
  apply no_quad d.odd_n d.co ha' hb' hc' hz _ he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (d.nz ha') (d.nz hb')) (pow_ne_zero 2 (d.nz hz)))
  linear_combination -hh

end Layer
end Six
end Fu

end Directions.BandGap.Lift
