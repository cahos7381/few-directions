/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixNorm
public import Lift30.Pencils.HalfPrimes

/-!
# Balanced groups of six odd-order roots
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

variable {ι : Type*} {m n p k : ℕ} {r z : ℂ} {T : Finset ι} {X : ι → ℂ}

def Balanced (T : Finset ι) (X : ι → ℂ) (r : ℂ) : Prop :=
  T.card≤3 ∨ T.card=6 ∧ ∃ A⊆T, A.card=3 ∧ (∏ i∈T, X i)=r*(∏ i∈A, X i)^2

/-- A putative counterexample to the six-term criterion.
A zero subsum can be removed during descent, leaving at most three terms. -/
structure Bad (T : Finset ι) (X : ι → ℂ) (m : ℕ) (r : ℂ) : Prop where
  odd : Odd m
  phase : r^m=1
  ne : r≠1
  roots : ∀ i∈T, (X i)^m=1
  split : Balanced T X r
  eq : (∑ i∈T, X i)*conj (∑ i∈T, X i)=(1-r)*conj (1-r)
  bad : ((∑ i∈T, X i)/(1-r))^(2*m)≠1

theorem norm_one_of (he : z*conj z=1) : ‖z‖=1 := by
  have hh := congrArg norm he
  rw [norm_mul,norm_conj,norm_one] at hh
  nlinarith [norm_nonneg z]

theorem divided_unit {a b : ℂ} (he : a*conj a=b*conj b) (hb : b≠0) : ‖a/b‖=1 := by
  apply norm_one_of
  rw [map_div₀,div_mul_div_comm,he,div_self (mul_ne_zero hb (by simpa using hb))]

theorem within (hm : 0<m) (hx : ∀ i∈T, (X i)^m=1) : (∑ i∈T, X i)∈cyc m :=
  sum_mem (fun i hi => mem_cyc hm (hx i hi))

theorem integral (hm : 0<m) (hx : ∀ i∈T, (X i)^m=1) : IsIntegral ℤ (∑ i∈T, X i) := by
  exact IsIntegral.sum _ fun i hi => IsIntegral.of_pow hm
    (by rw [hx _ hi];exact isIntegral_one)

theorem sum_zero_card (hm : Odd m) (hx : ∀ i∈T, (X i)^m=1)
    (ht : T.Nonempty) (he : ∑ i∈T, X i=0) : 3≤T.card := by
  have hh : 0<m := by obtain ⟨k,hk⟩ := hm;omega
  have hc := card_pos.mpr ht
  by_contra! h
  rcases show T.card=1 ∨ T.card=2 by omega with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton] at he
    exact unit_ne (root_unit hh (hx i (by simp))) he
  obtain ⟨i,j,heq,rfl⟩ := card_eq_two.mp h
  rw [sum_insert (by simpa using heq),sum_singleton] at he
  have hn := hx i (by simp)
  rw [eq_neg_of_add_eq_zero_left he,hm.neg_pow,hx j (by simp)] at hn
  norm_num at hn

namespace Bad
variable (b : Bad T X m r)
include b

theorem pos : 0<m := by obtain ⟨k,hk⟩ := b.odd;omega

theorem card : T.card≤6 := by rcases b.split with h|⟨h,_⟩ <;> omega

theorem nz : (∑ i∈T, X i)≠0 := by
  intro he
  have hh := b.eq
  rw [he,zero_mul] at hh
  exact mul_ne_zero (sub_ne_zero.mpr b.ne.symm) (show conj (1-r)≠0 by simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr b.ne.symm) hh.symm

theorem unit : ‖(∑ i∈T, X i)/(1-r)‖=1 := divided_unit b.eq (sub_ne_zero.mpr b.ne.symm)

theorem nonintegral : ¬IsIntegral ℤ ((∑ i∈T, X i)/(1-r)) := by
  intro hi
  exact b.bad (unit_order b.pos ((cyc m).div_mem (within b.pos b.roots)
    ((cyc m).sub_mem (cyc m).one_mem (mem_cyc b.pos b.phase))) hi b.unit)

theorem rotate (hz : z^m=1) : Bad T (fun i => z*X i) m r := by
  have hzm : z^(2*m)=1 := by rw [mul_comm,pow_mul,hz,one_pow]
  refine ⟨b.odd,b.phase,b.ne,fun i hi => by rw [mul_pow,hz,b.roots _ hi,one_mul],?_,?_,?_⟩
  · rcases b.split with h|⟨hc,A,ha,ha',he⟩
    · exact Or.inl h
    refine Or.inr ⟨hc,A,ha,ha',?_⟩
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,hc,ha',he]
    ring
  · rw [←mul_sum,map_mul,←b.eq]
    calc
      _ = z*conj z*((∑ i∈T,X i)*conj (∑ i∈T,X i)) := by ring
      _ = _ := by rw [unit_conj (root_unit b.pos hz),one_mul]
  rw [←mul_sum,mul_div_assoc,mul_pow,hzm,one_mul]
  exact b.bad

end Bad
end Six
end Fu

end Directions.BandGap.Lift
