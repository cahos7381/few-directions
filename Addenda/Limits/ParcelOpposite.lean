module

public import Addenda.Limits.ParcelWeights

/-!
# Cancellation at internal intersection nodes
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

def rest (S : Finset ι) (x y : ι → ℂ) (i j : ι) :=
  ∏ k∈(S.erase i).erase j, (track x y i-track x y k)

theorem peel (hj : j∈S) (hn : i≠j) (x y : ι → ℂ) :
    gaps S x y i=rest S x y i j*(track x y i-track x y j) :=
  (prod_erase_mul (S.erase i) (fun k => track x y i-track x y k)
    (mem_erase.mpr ⟨hn.symm,hj⟩)).symm

theorem rest_eval (ht : (track x y i).eval t=(track x y j).eval t) :
    (rest S x y i j).eval t=(rest S x y j i).eval t := by
  simp only [rest,eval_prod,eval_sub,ht,erase_right_comm]

theorem Clean.rest_ne (h : Clean S x y) (hi : i∈S) (hj : j∈S)
    (hn : i≠j) (ht : Gauge.slope x y i j=t) : (rest S x y i j).eval t≠0 := by
  rw [rest,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro k hk
  obtain ⟨hnk,hk⟩ := mem_erase.mp hk
  rw [eval_sub]
  apply sub_ne_zero.mpr
  intro he
  have ht' := (collision (h.ne hi (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm)).mp he
  exact hnk (h.unique hi hk (mem_erase.mpr ⟨hn.symm,hj⟩) (ht'.trans ht.symm))

theorem Clean.opposite (h : Clean S x y) (hi : i∈S) (hj : j∈S)
    (hn : i≠j) (ht : Gauge.slope x y i j=t) :
    (weight S x y i).eval t=-(weight S x y j).eval t := by
  have hw := h.fundamental hi
  rw [peel hj hn,←mul_assoc] at hw
  have ha : track x y i-track x y j≠0 := by
    intro he
    rw [he,mul_zero] at hw
    exact packet_ne _ hw.symm
  have hw' := h.fundamental hj
  rw [peel hi hn.symm,←mul_assoc,←neg_sub (track x y i),mul_neg,←neg_mul,←hw] at hw'
  have hh := congrArg (Polynomial.eval t) (mul_right_cancel₀ ha hw').symm
  rw [eval_mul,eval_neg,eval_mul,←neg_mul,←rest_eval ((collision (h.ne hi hj hn)).mpr ht)] at hh
  exact mul_right_cancel₀ (h.rest_ne hi hj hn ht) hh

def mate (S : Finset ι) (x y : ι → ℂ) (i : ι) (t : ℂ) :=
  if h : t ∈ seen S x y i then (mem_image.mp h).choose else i

theorem mate_hit (h : t∈seen S x y i) : mate S x y i t∈S.erase i ∧
    Gauge.slope x y i (mate S x y i t)=t := by
  rw [mate,dite_eq_left h]
  exact (mem_image.mp h).choose_spec

theorem mate_mem (hi : i∈S) (x y : ι → ℂ) (t : ℂ) : mate S x y i t∈S := by
  by_cases ht : t∈seen S x y i
  · exact (mem_erase.mp (mate_hit ht).1).2
  simpa [mate,ht] using hi

theorem Clean.mate_inv (h : Clean S x y) (hi : i∈S) (t : ℂ) :
    mate S x y (mate S x y i t) t=i := by
  by_cases ht : t∈seen S x y i
  · obtain ⟨hj,he⟩ := mate_hit ht
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have ht' : t∈seen S x y (mate S x y i t) :=
      mem_image.mpr ⟨i,mem_erase.mpr ⟨hn.symm,hi⟩,(symm _ _ _ _).trans he⟩
    exact h.unique hj (mate_hit ht').1 (mem_erase.mpr ⟨hn.symm,hi⟩)
      ((mate_hit ht').2.trans (he.symm.trans (symm _ _ _ _)))
  simp [mate,ht]

end Parcel

end Directions
