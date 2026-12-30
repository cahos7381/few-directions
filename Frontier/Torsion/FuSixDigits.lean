/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixData

/-!
# Grouping a torsion sum by its residue in a cyclic quotient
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

variable {ι : Type*} {p n : ℕ} {θ r : ℂ} {T : Finset ι} {X : ι → ℂ}

structure Digits (T : Finset ι) (X : ι → ℂ) (p n : ℕ) (θ : ℂ) where
  digit : ι → ℕ
  coeff : ι → ℂ
  bound : ∀ i∈T, digit i<p
  root : ∀ i∈T, (coeff i)^n=1
  eq : ∀ i∈T, X i=θ^(digit i)*coeff i

theorem group_exists (hp : 0<p) (hn : 0<n) (hz : IsPrimitiveRoot (θ^n) p)
    (hx : ∀ i∈T, (X i)^(p*n)=1) : Nonempty (Digits T X p n θ) := by
  let : NeZero p := ⟨hp.ne'⟩
  have he (i) (hi : i∈T) : ∃ j : ℕ, j<p ∧ (θ^n)^j=(X i)^n :=
    hz.eq_pow_of_pow_eq_one (by rw [←pow_mul,mul_comm,hx _ hi])
  choose! j hj heq using he
  have hθ : θ≠0 := by
    intro e
    have hh := hz.ne_zero hp.ne'
    exact hh (by rw [e,zero_pow hn.ne'])
  refine ⟨j,fun i => X i/θ^(j i),hj,fun i hi => ?_,fun i _ =>
    (mul_div_cancel₀ _ (pow_ne_zero _ hθ)).symm⟩
  rw [div_pow,←pow_mul,mul_comm (j i),pow_mul,heq _ hi,
    div_self (pow_ne_zero _ (unit_ne (root_unit (mul_pos hp hn) (hx i hi))))]

namespace Digits
variable (d : Digits T X p n θ) {j : ℕ}

def block (j : ℕ) := T.filter fun i => d.digit i=j

def sums (j : ℕ) := ∑ i∈d.block j, d.coeff i

def terms (j : ℕ) := ∑ i∈d.block j, X i

theorem mem {i} : i∈d.block j ↔ i∈T ∧ d.digit i=j := mem_filter

theorem sub (j) : d.block j⊆T := filter_subset _ _

theorem root_of_mem {i} (hi : i∈d.block j) : (d.coeff i)^n=1 :=
  d.root i (d.sub j hi)

theorem read {i} (hi : i∈d.block j) : X i=θ^j*d.coeff i := by
  obtain ⟨hi,hj⟩ := d.mem.mp hi
  rw [d.eq i hi,hj]

theorem term (j) : d.terms j=θ^j*d.sums j := by
  rw [terms,sums,mul_sum]
  exact sum_congr rfl fun _ h => d.read h

theorem sum_terms : ∑ j∈range p,d.terms j=∑ i∈T,X i :=
  sum_fiberwise_of_maps_to (g:=d.digit) (fun i hi => mem_range.mpr (d.bound i hi)) X

theorem sum_eq : ∑ i∈T,X i=∑ j∈range p,θ^j*d.sums j := by
  rw [←d.sum_terms]
  exact sum_congr rfl fun i _ => d.term i

theorem inside (hn : 0<n) (j : ℕ) : d.sums j∈cyc n :=
  within hn (fun _ h => d.root_of_mem h)

theorem integer (hn : 0<n) (j : ℕ) : IsIntegral ℤ (d.sums j) :=
  integral hn (fun _ h => d.root_of_mem h)

theorem size : ∑ j∈range p,(d.block j).card=T.card := by
  simpa only [block,sum_const,card_range,smul_eq_mul,mul_one] using
    (sum_fiberwise_of_maps_to (s:=T) (t:=range p) (g:=d.digit)
      (fun i hi => mem_range.mpr (d.bound i hi)) (fun _ => (1:ℕ)))

theorem product : (∏ i∈T,X i)=∏ j∈range p, θ^(j*(d.block j).card)*(∏ i∈d.block j,d.coeff i) := by
  rw [←prod_fiberwise_of_maps_to (s:=T) (t:=range p) (g:=d.digit)
    (fun i hi => mem_range.mpr (d.bound i hi)) X]
  apply prod_congr rfl
  intro j _
  rw [pow_mul,←prod_const,←prod_mul_distrib]
  exact prod_congr rfl fun i hi => d.read hi

end Digits
end Six
end Fu

end Directions.BandGap.Lift
