module

public import Addenda.Limits.ParcelCross
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Divided differences under deletion of one or two nodes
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

theorem diff_congr (he : ∀ i∈S, u i = v i) : diff S x u = diff S x v :=
  sum_congr rfl fun i hi => by rw [he i hi]

theorem diff_add (S : Finset ι) (x u v : ι → ℂ) :
    diff S x (fun i => u i + v i) = diff S x u + diff S x v := by
  simp only [diff,add_mul,sum_add_distrib]

theorem diff_sub (S : Finset ι) (x u v : ι → ℂ) :
    diff S x (fun i => u i - v i) = diff S x u - diff S x v := by
  simp only [diff,sub_mul,sum_sub_distrib]

theorem diff_coeff (hs : Set.InjOn x ↑S) (hp : p.natDegree < S.card) :
    diff S x (fun i => p.eval (x i)) = p.coeff (S.card-1) := by
  have he : p.degree < S.card :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  rw [Lagrange.coeff_eq_sum hs he]
  simp only [diff,denom,div_eq_mul_inv]

theorem diff_const (hs : Set.InjOn x ↑S) (hn : 0 < S.card) (a : ℂ) :
    diff S x (fun _ => a) = (C a).coeff (S.card-1) := by
  simpa only [eval_C] using diff_coeff (p:=C a) hs (by simpa using hn)

theorem denom_erase (hj : j∈S) (hn : i≠j) (x : ι → ℂ) :
    denom S x i = denom (S.erase j) x i * (x i-x j) := by
  rw [denom,denom,erase_right_comm]
  exact (prod_erase_mul _ (fun k => x i-x k) (mem_erase.mpr ⟨hn.symm,hj⟩)).symm

theorem diff_erase (hs : Set.InjOn x ↑S) (hj : j∈S) (z : ι → ℂ) :
    diff (S.erase j) x z = diff S x (fun i => (x i-x j)*z i) := by
  unfold diff
  rw [← sum_erase_add _ (fun i => (x i-x j)*z i*(denom S x i)⁻¹) hj,
    sub_self,zero_mul,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  have hn := (mem_erase.mp hi).1
  have hh : x i-x j≠0 := sub_ne_zero.mpr fun h => hn (hs (mem_erase.mp hi).2 hj h)
  rw [denom_erase hj hn,mul_inv]
  field_simp

theorem diff_factor (hs : Set.InjOn x ↑S) (hj : j∈S) (z : ι → ℂ) (a : ℂ) :
    diff S x (fun i => (x i-a)*z i) =
      diff (S.erase j) x z + (x j-a)*diff S x z := by
  rw [diff_erase hs hj]
  simp only [diff,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem diff_split (hs : Set.InjOn x ↑S) (hi : i∈S) (hj : j∈S) (hn : i≠j) (z : ι → ℂ) :
    diff S x z = (diff (S.erase j) x z-diff (S.erase i) x z)/(x i-x j) := by
  apply (eq_div_iff (sub_ne_zero.mpr fun h => hn (hs hi hj h))).mpr
  rw [diff_erase hs hi, diff_erase hs hj]
  simp only [diff,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

end Parcel

end Directions
