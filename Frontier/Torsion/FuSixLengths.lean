/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixOdd
public import Frontier.Torsion.FuSixEleven

/-!
# Lengths and products of the cyclic residue groups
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

variable {p n j : ℕ} {r z : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X p n r)

theorem one_coeff (h : (d.block j).card=1) :
    ∃ i∈d.block j, d.block j={i} ∧ d.sums j=d.coeff i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  exact ⟨i,by rw [hi];simp,hi,by rw [Digits.sums,hi,sum_singleton]⟩

theorem two_coeff (h : (d.block j).card=2) :
    ∃ i∈d.block j, ∃ k∈d.block j, i≠k ∧ d.block j={i,k} ∧
      d.sums j=d.coeff i+d.coeff k := by
  obtain ⟨i,k,hik,hi⟩ := card_eq_two.mp h
  exact ⟨i,by rw [hi];simp,k,by rw [hi];simp,hik,hi,
    by rw [Digits.sums,hi,sum_insert (by simpa using hik),sum_singleton]⟩

theorem three_coeff (h : (d.block j).card=3) :
    ∃ i∈d.block j, ∃ k∈d.block j, ∃ l∈d.block j, i≠k ∧ i≠l ∧ k≠l ∧
      d.block j={i,k,l} ∧ d.sums j=d.coeff i+d.coeff k+d.coeff l := by
  obtain ⟨i,k,l,h₁,h₂,h₃,hi⟩ := card_eq_three.mp h
  exact ⟨i,by rw [hi];simp,k,by rw [hi];simp,l,by rw [hi];simp,h₁,h₂,h₃,hi,
    by simp [Digits.sums,hi,h₁,h₂,h₃,add_assoc]⟩

theorem positive_len (h : d.sums j≠0) : 0<(d.block j).card := by
  by_contra! he
  exact h (by rw [Digits.sums,card_eq_zero.mp (by omega : (d.block j).card=0),sum_empty])

theorem zero_len (h : d.sums j=0) : (d.block j).card=0 ∨ 3≤(d.block j).card := by
  rcases Nat.eq_zero_or_pos (d.block j).card with ht|ht
  · exact Or.inl ht
  exact Or.inr (sum_zero_card d.odd_n (fun _ hi => d.root_of_mem hi) (card_pos.mp ht) h)

theorem odd_len (h : (d.sums j)^n=1) : (d.block j).card=1 ∨ 4≤(d.block j).card := by
  have hp := d.positive_len (j:=j) (unit_ne (root_unit d.pos h))
  by_contra! he
  rcases show (d.block j).card=2 ∨ (d.block j).card=3 by omega with hc|hc
  · obtain ⟨i,hi,k,hk,_,_,hs⟩ := d.two_coeff hc
    exact two_not_one d.odd_n (d.root_of_mem hi) (d.root_of_mem hk) h hs.symm
  obtain ⟨i,hi,k,hk,l,hl,_,_,_,_,hs⟩ := d.three_coeff hc
  exact three_not_one d.odd_n (d.root_of_mem hi) (d.root_of_mem hk) (d.root_of_mem hl) h hs.symm

theorem even_len (h : (d.sums j)^n= -1) : (d.block j).card=2 ∨ 4≤(d.block j).card := by
  have ha : (-d.sums j)^n=1 := by rw [d.odd_n.neg_pow,h,neg_neg]
  have hp := d.positive_len (j:=j) (neg_ne_zero.mp (unit_ne (root_unit d.pos ha)))
  by_contra! he
  rcases show (d.block j).card=1 ∨ (d.block j).card=3 by omega with hc|hc
  · obtain ⟨i,hi,_,hs⟩ := d.one_coeff hc
    rw [hs,d.root_of_mem hi] at h
    norm_num at h
  obtain ⟨i,hi,k,hk,l,hl,_,_,_,_,hs⟩ := d.three_coeff hc
  exact four_not_zero d.odd_n (d.root_of_mem hi) (d.root_of_mem hk) (d.root_of_mem hl)
    ha (by rw [←hs,add_neg_cancel])

theorem singleton_value (h : (d.block j).card=1) {i : ι} (hi : i∈d.block j) :
    d.coeff i=d.sums j := by
  obtain ⟨k,_,he,hs⟩ := d.one_coeff h
  rw [he,mem_singleton] at hi
  rw [hi,hs]

theorem singleton_power (h : (d.block j).card=1) : (d.sums j)^n=1 := by
  obtain ⟨i,hi,_,hs⟩ := d.one_coeff h
  rw [hs,d.root_of_mem hi]

theorem grouped (A : Finset ι) (ha : A⊆T) :
    (∏ i∈A,X i)=r^(∑ i∈A,d.digit i)*(∏ i∈A,d.coeff i) := by
  rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
  exact prod_congr rfl fun i hi => d.eq i (ha hi)

theorem raised (A : Finset ι) (ha : A⊆T) :
    (∏ i∈A,X i)^n=(r^n)^(∑ i∈A,d.digit i) := by
  rw [d.grouped A ha,mul_pow,←prod_pow,←pow_mul r,←pow_mul r,mul_comm _ n]
  rw [prod_congr rfl (show ∀ i∈A,d.coeff i^n=1 from fun i hi => d.root i (ha hi)),prod_const_one,mul_one]

theorem base_raised (A : Finset ι) (ha : A⊆T) :
    (∏ i∈A,X i)^p=(∏ i∈A,d.coeff i)^p := by
  rw [d.grouped A ha,mul_pow,←pow_mul r,mul_comm _ p,pow_mul r,d.phase.pow_eq_one,one_pow,one_mul]

end Layer
end Six
end Fu

end Directions.BandGap.Lift
