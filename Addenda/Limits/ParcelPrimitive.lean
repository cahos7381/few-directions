module

public import Addenda.Limits.ParcelFlat

/-!
# Antiderivatives with prescribed multiplicities at a finite set of nodes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ}

theorem primitive (q : ℂ[X]) : ∃ p, derivative p=q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/((n+1:ℕ):ℂ)),?_⟩
    rw [derivative_monomial,Nat.add_sub_cancel,div_mul_cancel₀ _ (by positivity)]

theorem raise_power (h : (X-C a)^n ∣ derivative p) :
    (X-C a)^(n+1) ∣ p-C (p.eval a) := by
  induction n with
  | zero =>
    rw [zero_add,pow_one,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih ((pow_dvd_pow _ (Nat.le_succ n)).trans h)
    have hd := congrArg derivative hq
    rw [map_sub,derivative_C,sub_zero,derivative_mul,derivative_pow,derivative_X_sub_C,
      mul_one,Nat.add_sub_cancel] at hd
    rw [hd,pow_succ] at h
    have hh : (X-C a)^n*(X-C a) ∣
        (X-C a)^n * (C ((n+1:ℕ):ℂ)*q+(X-C a)*derivative q) := by
      convert h using 1
      ring
    have he := (mul_dvd_mul_iff_left (pow_ne_zero n (X_sub_C_ne_zero a))).mp hh
    rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_mul,eval_sub,eval_X,
      eval_C,eval_C,sub_self,zero_mul,add_zero] at he
    rw [hq,pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr
      (IsRoot.def.mpr (eq_zero_of_ne_zero_of_mul_left_eq_zero (by positivity) he)))

theorem power_product (hs : A ⊆ B) (ha : ∀ i∈A, z i=a) :
    (X-C a)^A.card ∣ ∏ i∈B, (X-C (z i)) := by
  have he : (∏ i∈A, (X-C (z i))) = (X-C a)^A.card := by
    rw [prod_congr (s₂:=A) (g:=fun _ => X-C a) rfl (fun i hi => by rw [ha i hi]),prod_const]
  rw [←he]
  exact prod_dvd_prod_of_subset _ _ _ hs

theorem power_erase (hs : A ⊆ S) (ha : ∀ k∈A, z k=a) (hne : z i≠z j) :
    (X-C a)^(A.card-1) ∣ ∏ k∈(S.erase i).erase j, (X-C (z k)) := by
  let B := (A.erase i).erase j
  have hb : B ⊆ (S.erase i).erase j := erase_subset_erase _ (erase_subset_erase _ hs)
  have ht : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hc : A.card-1 ≤ B.card := by
    unfold B
    by_cases hi : i∈A
    · have hj : j∉A := fun hj => hne ((ha i hi).trans (ha j hj).symm)
      rw [erase_right_comm,erase_eq_of_notMem hj,card_erase_of_mem hi]
    rw [erase_eq_of_notMem hi]
    by_cases hj : j∈A
    · rw [card_erase_of_mem hj]
    rw [erase_eq_of_notMem hj]
    omega
  exact (pow_dvd_pow _ hc).trans (power_product hb (fun k hk => ha k (ht hk)))

end Parcel

end Directions
