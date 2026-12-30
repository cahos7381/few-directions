/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ResidueDirections

/-!
# Cancelling the highest coefficients of class interpolants

Each of r independent class indicators has an interpolant of degree at
most M. Set one indicator aside. A nonzero combination of the remaining
r−1 interpolants kills the highest r−2 coefficients and cannot be
constant. With derivative order one, this removes the entire loss in r
when all integers from one through n are units at the place.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse

variable {F ι : Type*} [Field F] {S : Finset ι} {E : Finset F} {V : Gauge F}
  {x y z : ι → F} {k L n : ℕ}

theorem interpolate_reduced (h : Regular S x y) (hc : Covers S x y z E)
    (hm : 1 < (S.image z).card) :
    ∃ H : F[X], 0 < H.natDegree ∧ H.natDegree + (S.image z).card ≤ E.card + 2 ∧
      ∀ i ∈ S, ∀ j ∈ S, z i = z j → H.eval (x i) = H.eval (x j) := by
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (S.image z).card)
  let A := (S.image z).erase b
  have hn : A.card = (S.image z).card - 1 := card_erase_of_mem hb
  have get (a : A) : ∃ H : F[X], H.natDegree ≤ E.card ∧
      ∀ i ∈ S, H.eval (x i) = if (a:F) = z i then 1 else 0 := by
    apply interpolate (z:=fun i => if (a:F) = z i then 1 else 0) h
    intro i hi j hj hij
    apply hc _ hi _ hj
    exact fun he => hij (by simp only [he])
  choose U hdeg hev using get
  let W (a : A) (j : Fin ((S.image z).card-2)) := (U a).coeff (E.card-j.val)
  have hw : ¬LinearIndependent F W := by
    intro hli
    have hu := hli.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] at hu
    omega
  obtain ⟨g,hg,a,ha⟩ := Fintype.not_linearIndependent_iff.mp hw
  let H := ∑ t : A, g t • U t
  have hval (i) (hi : i ∈ S) :
      H.eval (x i) = ∑ t : A, (if (t:F) = z i then g t else 0) := by
    unfold H
    rw [eval_finsetSum]
    exact sum_congr rfl fun t _ => by rw [eval_smul,hev _ i hi]; simp [smul_eq_mul]
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (mem_erase.mp a.property).2
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hb
  have hpos : 0 < H.natDegree := by
    have he : H.eval (x i) = g a := by
      rw [hval _ hi,hi']
      simp
    have hz : H.eval (x j) = 0 := by
      rw [hval _ hj,hj']
      exact sum_eq_zero fun t _ => ite_eq_right (mem_erase.mp t.property).1
    by_contra! hd
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C] at he hz
    exact ha (he.symm.trans hz)
  refine ⟨H,hpos,?_,fun i hi j hj he => by rw [hval i hi,hval j hj,he]⟩
  have hd : H.natDegree ≤ E.card :=
    natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_smul_le ..).trans (hdeg t)
  by_contra! hhigh
  let s : Fin ((S.image z).card-2) := ⟨E.card-H.natDegree,by omega⟩
  have hs : E.card-s.val = H.natDegree := by simp only [s]; omega
  have he := congrFun hg s
  rw [Finset.sum_apply,Pi.zero_apply] at he
  have hz : H.coeff (E.card-s.val) = 0 := by
    unfold H
    simpa only [finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,Pi.smul_apply,W] using he
  rw [hs,coeff_natDegree] at hz
  rw [leadingCoeff_eq_zero.mp hz,natDegree_zero] at hpos
  omega

theorem cross_reduced (hb : LocalBound V n k L) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : 1 < (S.image z).card) :
    S.card + k + (S.image z).card ≤ E.card + 2 + (S.image z).card * (k + L) := by
  by_cases hq : S.card ≤ E.card + 2 - (S.image z).card
  · have he := (card_image_le (s:=S) (f:=z))
    have hi := (Nat.le_add_right k L).trans
      (Nat.le_mul_of_pos_left (k+L) (by omega : 0 < (S.image z).card))
    omega
  obtain ⟨H,hpos,hd,hval⟩ := interpolate_reduced h hc hm
  have hu : ∀ t ∈ S.image x, ∃ a ∈ S.image z, V.ge 1 (t-a) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨z i,mem_image_of_mem _ hi,hr.close _ hi⟩
  have hw : ∀ a ∈ S.image z, ∃ c : F, ∀ t ∈ S.image x, V.ge 1 (t-a) → H.eval t = c := by
    intro a ha
    obtain ⟨j,hj,hj'⟩ := mem_image.mp ha
    refine ⟨H.eval (x j),?_⟩
    intro t ht he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hval _ hi _ hj ((hr.eq_of_close ha hi he).trans hj'.symm)
  have hs := hb _ _ H (card_pos.mp (by omega : 0 < (S.image z).card))
    hpos (by omega) hr.separate hu hw
  rw [card_image_of_injOn h.sep] at hs
  omega

theorem cross_first (hb : LocalBound V n 1 L) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : 1 < (S.image z).card) :
    S.card ≤ E.card + 1 + (S.image z).card * L := by
  have he := cross_reduced hb hn h hc hr hm
  rw [mul_add,mul_one] at he
  omega

theorem cross_exact (hb : LocalBound V n 1 0) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : 1 < (S.image z).card) :
    S.card ≤ E.card + 1 := by
  simpa using cross_first hb hn h hc hr hm

end Directions.MarkedSlope
