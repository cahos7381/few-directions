/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixShapes

/-!
# Cubic residues determine the three choices of the distinguished half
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

variable {n j : ℕ} {r : ℂ} {ι : Type*} {T A : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X 3 n r)

def part (A : Finset ι) (j : ℕ) := ∏ i∈A∩d.block j,d.coeff i
def full (j : ℕ) := ∏ i∈d.block j,d.coeff i

theorem part_zero (h : (A∩d.block j).card=0) : d.part A j=1 := by
  rw [part,card_eq_zero.mp h,prod_empty]

theorem part_all (h : (A∩d.block j).card=(d.block j).card) : d.part A j=d.full j := by
  rw [part,eq_of_subset_of_card_le inter_subset_right h.ge,full]

theorem part_map (ha : A⊆T) (j : ℕ) :
    (A.filter fun i => d.digit i=j)=A∩d.block j := by
  ext i
  simp only [mem_filter,mem_inter,d.mem]
  exact ⟨fun h => ⟨h.1,ha h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem part_prod (ha : A⊆T) :
    (∏ i∈A,d.coeff i)=d.part A 0*d.part A 1*d.part A 2 := by
  rw [←prod_fiberwise_of_maps_to (s:=A) (t:=range 3) (g:=d.digit)
    (fun i hi => mem_range.mpr (d.bound i (ha hi))) d.coeff]
  simp [prod_range_succ,d.part_map ha,part]

theorem prod_balance (ha : A⊆T) (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2) :
    d.full 0*d.full 1*d.full 2=(d.part A 0*d.part A 1*d.part A 2)^2 := by
  have ht (j : ℕ) : d.part T j=d.full j := by rw [part,inter_eq_right.mpr (d.sub j),full]
  have h := d.coeff_balance ha hb
  rwa [d.part_prod Subset.rfl,d.part_prod ha,ht,ht,ht] at h

theorem choice (ha : A⊆T) (hc : A.card=3) (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2)
    (hs : (d.block 1).card=(d.block 2).card) :
    ((A∩d.block 0).card=0 ∧ (A∩d.block 1).card=2 ∧ (A∩d.block 2).card=1) ∨
    ((A∩d.block 0).card=1 ∧ (A∩d.block 1).card=0 ∧ (A∩d.block 2).card=2) ∨
    ((A∩d.block 0).card=2 ∧ (A∩d.block 1).card=1 ∧ (A∩d.block 2).card=0) := by
  have hp := d.phase.pow_of_coprime n d.co.symm
  have hs' : (∑ i∈T,d.digit i)=3*(d.block 2).card := by
    rw [d.digit_total]
    simp [sum_range_succ,hs]
    omega
  have hu := d.digit_balance ha hb
  rw [hs',pow_mul,hp.pow_eq_one,one_pow] at hu
  have hv := hp.dvd_of_pow_eq_one _ hu.symm
  rw [d.digit_sum ha] at hv
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,mul_one] at hv
  have hw := card_eq_sum_card_fiberwise (s:=A) (t:=range 3) (f:=d.digit)
    (fun i hi => mem_range.mpr (d.bound i (ha hi)))
  simp only [sum_range_succ,sum_range_zero,zero_add,d.part_map ha] at hw
  have aux (i j k : ℕ) (h : i+j+k=3) (h' : 3∣1+2*(j+k*2)) :
      (i=0 ∧ j=2 ∧ k=1) ∨ (i=1 ∧ j=0 ∧ k=2) ∨ (i=2 ∧ j=1 ∧ k=0) := by
    have hj : j≤3 := by omega
    have hk : k≤3 := by omega
    interval_cases j <;> interval_cases k <;> norm_num at h' <;> omega
  exact aux _ _ _ (hw.symm.trans hc) hv

theorem full_two (h : (d.block j).card=2) :
    ∃ a b : ℂ, a^n=1 ∧ b^n=1 ∧ d.sums j=a+b ∧ d.full j=a*b := by
  obtain ⟨i,hi,k,hk,hne,he,hs⟩ := d.two_coeff h
  exact ⟨_,_,d.root_of_mem hi,d.root_of_mem hk,hs,
    by rw [full,he,prod_insert (by simpa using hne),prod_singleton]⟩

theorem full_one (h : (d.block j).card=1) : d.full j=d.sums j := by
  obtain ⟨i,_,he,hs⟩ := d.one_coeff h
  rw [full,he,prod_singleton,hs]

theorem equal_prod (h₁ : (d.block 1).card=2) (h₂ : (d.block 2).card=2) :
    d.full 1=d.full 2 := by
  obtain ⟨a,b,ha,hb,hu,hv⟩ := d.full_two h₁
  obtain ⟨c,e,hc,he,hw,hr⟩ := d.full_two h₂
  have h := pair_determine (root_unit d.pos ha) (root_unit d.pos hb) (root_unit d.pos hc)
    (root_unit d.pos he) (hu.symm.trans (d.equal_third.trans hw)) (never_neg ha hb d.odd_n)
  rw [hv,hr]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact mul_comm _ _

end Layer
end Six
end Fu

end Directions.BandGap.Lift
