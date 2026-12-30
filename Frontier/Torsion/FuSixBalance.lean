/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixLengths

/-!
# Projecting the balancing condition onto the two coprime factors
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

variable {p n : ℕ} {r z ω : ℂ} {ι : Type*} {T A : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X p n r)

theorem coeff_balance (ha : A⊆T) (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2) :
    (∏ i∈T,d.coeff i)=(∏ i∈A,d.coeff i)^2 := by
  have ht (B : Finset ι) (h : B⊆T) : (∏ i∈B,d.coeff i)^n=1 := by
    rw [←prod_pow,prod_congr rfl (show ∀ i∈B,d.coeff i^n=1 from fun i hi => d.root i (h hi)),
      prod_const_one]
  have hh := congrArg (fun x : ℂ => x^p) hb
  simp only [mul_pow,d.phase.pow_eq_one,one_mul] at hh
  rw [d.base_raised T Subset.rfl,←pow_mul,mul_comm (2:ℕ),pow_mul,d.base_raised A ha] at hh
  apply (div_eq_one_iff_eq (pow_ne_zero 2 (unit_ne (root_unit d.pos (ht A ha))))).mp
  apply coprime_one d.co
  · rw [div_pow,hh,←pow_mul,←pow_mul,mul_comm p,div_self
      (pow_ne_zero _ (unit_ne (root_unit d.pos (ht A ha))))]
  rw [div_pow,ht T Subset.rfl,←pow_mul,mul_comm (2:ℕ),pow_mul,ht A ha,one_pow,div_one]

theorem digit_balance (ha : A⊆T) (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2) :
    (r^n)^(∑ i∈T,d.digit i)=(r^n)^(1+2*(∑ i∈A,d.digit i)) := by
  have h := congrArg (fun x : ℂ => x^n) hb
  simp only [mul_pow] at h
  rw [d.raised T Subset.rfl,←pow_mul _ 2 n,mul_comm (2:ℕ),pow_mul _ n 2,d.raised A ha] at h
  rw [h,pow_add,pow_one,mul_comm (2:ℕ),pow_mul (r^n)]

theorem digit_sum (ha : A⊆T) :
    ∑ i∈A,d.digit i=∑ j∈range p,(A∩d.block j).card*j := by
  have he (j : ℕ) : (A.filter fun i => d.digit i=j)=A∩d.block j := by
    ext i
    simp only [mem_filter,mem_inter,d.mem]
    exact ⟨fun h => ⟨h.1,ha h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [←sum_fiberwise_of_maps_to (s:=A) (t:=range p) (g:=d.digit)
    (fun i hi => mem_range.mpr (d.bound i (ha hi))) d.digit]
  apply sum_congr rfl
  intro j _
  rw [←he j]
  have h : ∀ i∈A.filter (fun i => d.digit i=j),d.digit i=j := fun _ hi => (mem_filter.mp hi).2
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

theorem digit_total : ∑ i∈T,d.digit i=∑ j∈range p,(d.block j).card*j := by
  rw [d.digit_sum (Subset.rfl : T⊆T)]
  exact sum_congr rfl fun j _ => by rw [inter_eq_right.mpr (d.sub j)]

theorem isolated {i : ι} (hi : i∈T) (h₀ : d.coeff i=z*ω)
    (hs : ∀ j∈T,j≠i → d.coeff j=z) (ho : ω≠1) (hn : ω≠0) (hz : z≠0)
    (hc : 3<T.card) : False := by
  rcases d.bad.split with h|⟨h,A,ha,hc',hb⟩
  · omega
  have hv (B : Finset ι) (hsb : B⊆T) :
      (∏ j∈B,d.coeff j)=z^B.card*(if i∈B then ω else 1) := by
    have hh (j : ι) (hj : j∈B) : d.coeff j=z*(if i=j then ω else 1) := by
      split
      · rename_i e;subst j;exact h₀
      rename_i e
      rw [hs _ (hsb hj) (Ne.symm e),mul_one]
    rw [prod_congr rfl hh,prod_mul_distrib,prod_const,prod_ite_eq]
  have he := d.coeff_balance ha hb
  rw [hv T Subset.rfl,hv A ha,ite_eq_left hi,h,hc',mul_pow,←pow_mul] at he
  have ht := mul_left_cancel₀ (pow_ne_zero 6 hz) he
  split at ht
  · rw [sq] at ht
    exact ho (mul_left_cancel₀ hn (ht.symm.trans (mul_one _).symm))
  exact ho (by simpa using ht)

end Layer
end Six
end Fu

end Directions.BandGap.Lift
