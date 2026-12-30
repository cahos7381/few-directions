/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixBalance
public import Frontier.Torsion.FuSixShort
public import Frontier.Torsion.FuSixFive

/-!
# Only two possible partitions at the third roots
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

variable {n i j : ℕ} {r : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X 3 n r)

theorem equal_third : d.sums 1=d.sums 2 := d.mirror 1 2 (by decide) (by decide) (by decide)

theorem at_three : (d.sums 0-d.sums 1)*conj (d.sums 0-d.sums 1)=3 := by
  have ha := geom d.phase.pow_eq_one (d.phase.ne_one (by decide))
  norm_num [sum_range_succ] at ha
  have hc : conj r=r^2 := by simpa using conj_power (i:=1) (j:=2) d.phase (by decide) (by decide)
  have hs : ∑ i∈T,X i=d.sums 0-d.sums 1 := by
    rw [d.sum_eq]
    norm_num [sum_range_succ]
    rw [←d.equal_third]
    linear_combination d.sums 1*ha
  rw [←hs,d.bad.eq,complementary (root_unit d.bad.pos d.bad.phase),hc]
  linear_combination -ha

theorem third_sum : (d.block 0).card+(d.block 1).card+(d.block 2).card=T.card := by
  simpa [sum_range_succ] using d.size

theorem third_active : d.sums 0≠0 ∧ d.sums 1≠0 := by
  have hh := d.at_three
  have hc := d.bad.card
  have hu := d.third_sum
  constructor
  · intro e
    rw [e,zero_sub,map_neg,neg_mul_neg] at hh
    rcases show (d.block 1).card≤3 ∨ (d.block 2).card≤3 by omega with h|h
    · exact no_short d.odd_n d.co (fun _ h => d.root_of_mem h) h hh
    rw [d.equal_third] at hh
    exact no_short d.odd_n d.co (fun _ h => d.root_of_mem h) h hh
  intro e
  rw [e,sub_zero] at hh
  have h₀ : 3<(d.block 0).card :=
    lt_of_not_ge (fun h => no_short d.odd_n d.co (fun _ h => d.root_of_mem h) h hh)
  have h₁ := d.zero_len e
  have h₂ := d.zero_len (d.equal_third.symm.trans e)
  have he (i) (hi : i∈T) : d.digit i=0 := by
    have hr := d.bound i hi
    have ht := card_pos.mpr
      (show (d.block (d.digit i)).Nonempty from ⟨i,d.mem.mpr ⟨hi,rfl⟩⟩)
    by_contra hn
    rcases show d.digit i=1 ∨ d.digit i=2 by omega with h|h <;> rw [h] at ht <;> omega
  rcases d.bad.split with h|⟨_,A,ha,_,hb⟩
  · omega
  have ht := d.digit_balance ha hb
  rw [sum_eq_zero he,sum_eq_zero (fun i h => he i (ha h)),pow_zero,mul_zero,add_zero,pow_one] at ht
  exact (d.phase.pow_of_coprime n d.co.symm).ne_one (by decide) ht.symm

theorem no_two_three (hei : (d.block i).card=2) (hej : (d.block j).card=3)
    (he : d.sums i=d.sums j) : False := by
  obtain ⟨a,ha,b,hb,_,_,h₁⟩ := d.two_coeff hei
  obtain ⟨x,hx,y,hy,z,hz,_,_,_,_,h₂⟩ := d.three_coeff hej
  exact three_not_two d.odd_n d.co (d.root_of_mem hx) (d.root_of_mem hy)
    (d.root_of_mem hz) (d.root_of_mem ha) (d.root_of_mem hb) (h₂.symm.trans (he.symm.trans h₁))

theorem partition_three :
    ∃ A⊆T, A.card=3 ∧ (∏ i∈T,X i)=r*(∏ i∈A,X i)^2 ∧
      (((d.block 0).card=4 ∧ (d.block 1).card=1 ∧ (d.block 2).card=1) ∨
       ((d.block 0).card=2 ∧ (d.block 1).card=2 ∧ (d.block 2).card=2)) := by
  obtain ⟨hz,ho⟩ := d.third_active
  have ht := d.third_sum
  have p₀ := d.positive_len hz
  have p₁ := d.positive_len ho
  have p₂ := d.positive_len (d.equal_third.symm ▸ ho : d.sums 2≠0)
  have hc := d.bad.card
  have ha (h : (d.block 1).card=1) :=
    d.odd_len (j:=2) (by rw [←d.equal_third];exact d.singleton_power h)
  have hb (h : (d.block 2).card=1) :=
    d.odd_len (j:=1) (by rw [d.equal_third];exact d.singleton_power h)
  have hn (h : (d.block 0).card=1) (h' : (d.block 1).card=1 ∨ (d.block 2).card=1) : False := by
    apply no_gap d.pos d.co (d.inside d.pos 0) (d.inside d.pos 1)
      (root_unit d.pos (d.singleton_power h)) _ d.at_three
    rcases h' with h'|h'
    · exact root_unit d.pos (d.singleton_power h')
    rw [d.equal_third]
    exact root_unit d.pos (d.singleton_power h')
  have h₁ (h : (d.block 1).card=2) (h' : (d.block 2).card=3) :=
    d.no_two_three h h' d.equal_third
  have h₂ (h : (d.block 2).card=2) (h' : (d.block 1).card=3) :=
    d.no_two_three h h' d.equal_third.symm
  rcases d.bad.split with h|⟨h,A,hA,hc',he⟩
  · exact (hn (by omega) (by omega)).elim
  refine ⟨A,hA,hc',he,?_⟩
  by_cases he₁ : (d.block 1).card=1
  · have := ha he₁
    left
    by_cases he₀ : (d.block 0).card=1
    · exact (hn he₀ (Or.inl he₁)).elim
    omega
  by_cases he₂ : (d.block 2).card=1
  · have := hb he₂
    exact (hn (by omega) (Or.inr he₂)).elim
  right
  by_cases h₀ : (d.block 0).card=1
  · by_cases h' : (d.block 1).card=2
    · exact (h₁ h' (by omega)).elim
    exact (h₂ (by omega) (by omega)).elim
  omega

end Layer
end Six
end Fu

end Directions.BandGap.Lift
