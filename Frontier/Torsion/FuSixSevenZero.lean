/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSevenShape
public import Frontier.Torsion.FuSixBalance

/-!
# Excluding sparse coefficient patterns of order seven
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

variable {n : ℕ} {r W ω : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}
namespace Layer
variable (d : Layer T X 7 n r)

theorem seven_sum :
    (d.block 0).card+(d.block 1).card+(d.block 2).card+(d.block 3).card+
      (d.block 4).card+(d.block 5).card+(d.block 6).card=T.card := by
  simpa [sum_range_succ] using d.size

theorem seven_digits (h₁ : (d.block 1).card=0) (h₂ : (d.block 2).card=1)
    (h₃ : (d.block 3).card=0) (h₄ : (d.block 4).card=0)
    (h₅ : (d.block 5).card=1) (h₆ : (d.block 6).card=0)
    (ht : 3<T.card) : False := by
  rcases d.bad.split with h|⟨_,A,ha,_,he⟩
  · omega
  have hd := d.digit_balance ha he
  rw [d.digit_total,d.digit_sum ha] at hd
  have hf (k) : (A∩d.block k).card≤(d.block k).card := card_le_card inter_subset_right
  have f₁ := hf 1
  have f₂ := hf 2
  have f₃ := hf 3
  have f₄ := hf 4
  have f₅ := hf 5
  have f₆ := hf 6
  have hs : ∑ j∈range 7,(d.block j).card*j=7 := by
    norm_num [sum_range_succ,h₁,h₂,h₃,h₄,h₅,h₆]
  have hr := d.phase.pow_of_coprime n d.co.symm
  rw [hs,hr.pow_eq_one] at hd
  have hg := hr.dvd_of_pow_eq_one _ hd.symm
  norm_num [sum_range_succ] at hg
  omega

set_option maxHeartbeats 1200000 in
theorem seven_zero (hw : W^(2*n)=1) (ho : ω^n=1)
    (hz : d.sums 0= -ω*W) (h₁ : d.sums 1=0) (h₂ : d.sums 2=W) (h₃ : d.sums 3=0) :
    False := by
  have h₄ := (d.mirror 4 3 (by decide) (by decide) (by decide)).trans h₃
  have h₅ := (d.mirror 5 2 (by decide) (by decide) (by decide)).trans h₂
  have h₆ := (d.mirror 6 1 (by decide) (by decide) (by decide)).trans h₁
  have he₁ := d.zero_len h₁
  have he₃ := d.zero_len h₃
  have he₄ := d.zero_len h₄
  have he₆ := d.zero_len h₆
  have hc := d.bad.card
  have ht := d.seven_sum
  rw [mul_comm,pow_mul] at hw
  rcases sq_eq_one_iff.mp hw with h|h
  · have he₀ := d.even_len (j:=0) (by rw [hz,mul_pow,d.odd_n.neg_pow,ho,h,mul_one])
    have he₂ := d.odd_len (j:=2) (by rw [h₂,h])
    have he₅ := d.odd_len (j:=5) (by rw [h₅,h])
    exact d.seven_digits (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have he₀ := d.odd_len (j:=0) (by rw [hz,mul_pow,d.odd_n.neg_pow,ho,h];norm_num)
  have he₂ := d.even_len (j:=2) (by rw [h₂,h])
  have he₅ := d.even_len (j:=5) (by rw [h₅,h])
  rcases d.bad.split with h|⟨h,_⟩ <;> omega

theorem seven_shift (h₁ : d.sums 1=ω*W) (h₂ : d.sums 2=ω*W+W)
    (h₃ : d.sums 3=ω*W) (hw : W≠0) (hp : IsPrimitiveRoot ω 3) (ho : ω^n=1) :
    False := by
  have h₄ := (d.mirror 4 3 (by decide) (by decide) (by decide)).trans h₃
  have h₅ := (d.mirror 5 2 (by decide) (by decide) (by decide)).trans h₂
  have h₆ := (d.mirror 6 1 (by decide) (by decide) (by decide)).trans h₁
  have hn := hp.ne_zero (by decide)
  have hv : ω*W+W= -ω^2*W := by
    linear_combination W*(HalfFan.Residue.primitive_cube hp)
  have hN := mul_ne_zero hn hw
  have hN' : ω*W+W≠0 := hv.symm ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) hw
  have e₁ := d.positive_len (h₁.symm ▸ hN : d.sums 1≠0)
  have e₂ := d.positive_len (h₂.symm ▸ hN' : d.sums 2≠0)
  have e₃ := d.positive_len (h₃.symm ▸ hN : d.sums 3≠0)
  have e₄ := d.positive_len (h₄.symm ▸ hN : d.sums 4≠0)
  have e₅ := d.positive_len (h₅.symm ▸ hN' : d.sums 5≠0)
  have e₆ := d.positive_len (h₆.symm ▸ hN : d.sums 6≠0)
  have hc := d.bad.card
  have ht := d.seven_sum
  have a := d.singleton_power (j:=1) (by omega)
  have b := d.singleton_power (j:=2) (by omega)
  rw [h₁,mul_pow,ho,one_mul] at a
  rw [h₂,hv,mul_pow,d.odd_n.neg_pow,←pow_mul,mul_comm (2:ℕ),pow_mul,ho,one_pow,a] at b
  norm_num at b

end Layer
end Six
end Fu

end Directions.BandGap.Lift
