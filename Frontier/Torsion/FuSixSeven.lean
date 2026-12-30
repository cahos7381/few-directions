/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSevenZero

/-!
# Exclusion of the prime seven by the two triple products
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

variable {n : ℕ} {r W z ω : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X 7 n r)

theorem seven_two (hz : z^n=1) (hω : ω^n=1) (hs : d.sums 0=z+z*ω)
    (hc : (d.block 0).card=2) :
    ∃ i∈d.block 0,d.coeff i=z*ω ∧ ∀ j∈d.block 0,j≠i → d.coeff j=z := by
  obtain ⟨i,hi,k,hk,_,ht,he⟩ := d.two_coeff hc
  have h := pair_determine (root_unit d.pos (d.root_of_mem hi)) (root_unit d.pos (d.root_of_mem hk))
    (root_unit d.pos hz) (root_unit d.pos (show (z*ω)^n=1 by rw [mul_pow,hz,hω,one_mul]))
    (he.symm.trans hs) (never_neg (d.root_of_mem hi) (d.root_of_mem hk) d.odd_n)
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨k,hk,h₂,fun j hj hjk => ?_⟩
    rw [ht,mem_insert,mem_singleton] at hj
    rwa [hj.resolve_right hjk]
  refine ⟨i,hi,h₁,fun j hj hji => ?_⟩
  rw [ht,mem_insert,mem_singleton] at hj
  rwa [hj.resolve_left hji]

set_option maxHeartbeats 1500000 in
theorem seven_last (hz : z≠0) (hω : IsPrimitiveRoot ω 3) (ho : ω^n=1)
    (h₀ : d.sums 0=z+z*ω) (h₁ : d.sums 1=z) (h₂ : d.sums 2=0) (h₃ : d.sums 3=z) :
    False := by
  have h₄ := (d.mirror 4 3 (by decide) (by decide) (by decide)).trans h₃
  have h₅ := (d.mirror 5 2 (by decide) (by decide) (by decide)).trans h₂
  have h₆ := (d.mirror 6 1 (by decide) (by decide) (by decide)).trans h₁
  have hn := hω.ne_zero (by decide)
  have hv : z+z*ω= -ω^2*z := by linear_combination z*(HalfFan.Residue.primitive_cube hω)
  have hn₀ : z+z*ω≠0 := hv.symm ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) hz
  have e₀ := d.positive_len (h₀.symm ▸ hn₀ : d.sums 0≠0)
  have e₁ := d.positive_len (h₁.symm ▸ hz : d.sums 1≠0)
  have e₂ := d.zero_len h₂
  have e₃ := d.positive_len (h₃.symm ▸ hz : d.sums 3≠0)
  have e₄ := d.positive_len (h₄.symm ▸ hz : d.sums 4≠0)
  have e₅ := d.zero_len h₅
  have e₆ := d.positive_len (h₆.symm ▸ hz : d.sums 6≠0)
  have hc := d.bad.card
  have ht := d.seven_sum
  have hzn : z^n=1 := by
    rcases show (d.block 1).card=1 ∨ (d.block 3).card=1 by omega with h|h
    · rw [←h₁];exact d.singleton_power h
    rw [←h₃];exact d.singleton_power h
  have hw : (d.sums 0)^n= -1 := by
    rw [h₀,hv,mul_pow,d.odd_n.neg_pow,←pow_mul,mul_comm (2:ℕ),pow_mul,ho,one_pow,hzn,mul_one]
  have hl := d.even_len hw
  obtain ⟨i,hi,hi',his⟩ := d.seven_two hzn ho h₀ (by omega)
  apply d.isolated (d.sub 0 hi) hi' _ (hω.ne_one (by decide)) hn hz (by omega)
  intro j hj he
  have hj' : j∈d.block (d.digit j) := d.mem.mpr ⟨hj,rfl⟩
  have hp := card_pos.mpr (show (d.block (d.digit j)).Nonempty from ⟨j,hj'⟩)
  have hlt := d.bound j hj
  by_cases hzero : d.digit j=0
  · exact his j (hzero ▸ hj') he
  have hk : d.digit j≠2 ∧ d.digit j≠5 := by
    constructor <;> intro e <;> rw [e] at hp <;> omega
  rcases show d.digit j=1 ∨ d.digit j=3 ∨ d.digit j=4 ∨ d.digit j=6 by omega with h|h|h|h
  · rw [h] at hj'
    exact (d.singleton_value (by omega) hj').trans h₁
  · rw [h] at hj'
    exact (d.singleton_value (by omega) hj').trans h₃
  · rw [h] at hj'
    exact (d.singleton_value (by omega) hj').trans h₄
  rw [h] at hj'
  exact (d.singleton_value (by omega) hj').trans h₆

include d
theorem no_seven : False := by
  obtain ⟨W,ω,hw,hp,ho,h₀,h₁,h₂⟩ := d.pattern
  have hn := unit_ne (root_unit (by have := d.pos;omega : 0<2*n) hw)
  by_cases h : d.sums 3=0
  · rw [h,zero_sub,←neg_mul] at h₀
    rw [h,zero_add] at h₂
    exact d.seven_zero hw ho h₀ (h₁.trans h) h₂ h
  by_cases hz : d.sums 0=0
  · have hc := (sub_eq_zero.mp (h₀.symm.trans hz))
    exact d.seven_shift (h₁.trans hc) (by rw [h₂,hc]) hc hn hp ho
  by_cases he : d.sums 2=0
  · have hc := eq_neg_of_add_eq_zero_left (h₂.symm.trans he)
    apply d.seven_last h hp ho _ h₁ he rfl
    rw [h₀,hc]
    ring
  have h₄ := d.mirror 4 3 (by decide) (by decide) (by decide)
  have h₅ := d.mirror 5 2 (by decide) (by decide) (by decide)
  have h₆ := d.mirror 6 1 (by decide) (by decide) (by decide)
  have e₀ := d.positive_len hz
  have e₁ := d.positive_len (h₁.symm ▸ h : d.sums 1≠0)
  have e₂ := d.positive_len he
  have e₃ := d.positive_len h
  have e₄ := d.positive_len (h₄.symm ▸ h : d.sums 4≠0)
  have e₅ := d.positive_len (h₅.symm ▸ he : d.sums 5≠0)
  have e₆ := d.positive_len (h₆.symm ▸ h₁.symm ▸ h : d.sums 6≠0)
  have hc := d.bad.card
  have ht := d.seven_sum
  omega

end Layer
end Six
end Fu

end Directions.BandGap.Lift
