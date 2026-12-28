module

public import Directions.Occupancy.LooseRows

/-!
# Extracting dense rows without a general position assumption
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {R : Finset ℝ} {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

namespace Scene

variable (a : Scene S P R) {B : ℕ → Finset ℂ} {q r : Coeff}

def augment (B : ℕ → Finset ℂ) (T : Finset ℂ) (q : Coeff) (i : ℕ) :=
  B i ∪ (if a.allowed i q then T else ∅)

theorem augment_sub (h : ∀ i ∈ I, B i ⊆ O \ A) (hs : A ⊆ O) (q : Coeff) :
    ∀ i ∈ I, a.augment B A q i ⊆ O := by
  intro i hi
  refine union_subset ((h i hi).trans sdiff_subset) ?_
  split_ifs
  · exact hs
  exact empty_subset _

theorem augment_safe (hI : ∀ i ∈ I, i+2 < S.card)
    (ho : O ⊆ P) (h : a.Safe I B b) (q : Coeff) :
    a.Safe I (a.augment B (locus O q) q) (b+4) := by
  intro i hi r hr he
  by_cases ht : ¬a.allowed i q
  · rw [augment,ite_eq_right ht,union_empty]
    exact (h i hi r hr he).trans (Nat.le_add_right ..)
  have hu := not_not.mp ht
  rw [augment,ite_eq_left hu,locus,filter_union]
  apply le_trans (card_union_le ..)
  refine Nat.add_le_add (h i hi r hr he) ?_
  let T := (locus O q).filter fun x => eval x r = 0
  have ha : T ⊆ P := (filter_subset ..).trans ((locus_subset O q).trans ho)
  have hq (x) (hx : x ∈ T) : eval x q = 0 := (mem_filter.mp (mem_filter.mp hx).1).2
  by_cases hg : General (locus P q)
  · have hs : T ⊆ locus P q := fun x hx => mem_filter.mpr ⟨ha hx,hq _ hx⟩
    exact limit (hg.mono hs) hq (Subset.refl _) (on_conic.mpr ⟨r,hr,fun x hx =>
      (mem_insert.mp hx).elim (fun e => e ▸ he _ (mem_insert_self ..))
        (fun hx => (mem_filter.mp hx).2)⟩) hu.1
  exact Loose.bounded (a.sep.mono (coe_subset.mpr ha)) hq hr
    (fun _ hx => (mem_filter.mp hx).2) (a.g.gen.mono (a.tri_sub (hI i hi)))
    (a.tri_card (hI i hi)).ge he (hu.2 hg)

theorem augment_count (h : ∀ i ∈ I, B i ⊆ O \ A) (q : Coeff) :
    ∑ i ∈ I, (a.augment B A q i).card =
      (∑ i ∈ I, (B i).card)+(a.protectedRows I q).card*A.card := by
  have hc (i) (hi : i ∈ I) :
      (a.augment B A q i).card = (B i).card + if a.allowed i q then A.card else 0 := by
    have hd : Disjoint (B i) A := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h i hi hx)).2
    unfold augment
    split_ifs
    · exact card_union_of_disjoint hd
    simp
  rw [sum_congr rfl hc,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,protectedRows]

end Scene

namespace Scene

variable (a : Scene S P R)

theorem all_safe (h : ∀ q : Coeff, q ≠ 0 → (locus O q).card ≤ b) (I : Finset ℕ) (k : ℕ) :
    ∃ B : ℕ → Finset ℂ, (∀ i ∈ I, B i ⊆ O) ∧ a.Safe I B (b+4*k) ∧
      (I.card-4)*O.card ≤ 2*∑ i ∈ I, (B i).card := by
  refine ⟨fun _ => O,fun _ _ => Subset.refl _,fun _ _ q hq _ =>
    (h q hq).trans (Nat.le_add_right ..),?_⟩
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (by omega)

theorem protect (hI : ∀ i ∈ I, i+2 < S.card) (hs : 20 ≤ I.card)
    (ho : O ⊆ P) (hf : a.Free I O) (hk : O.card ≤ (k+1)*b) :
    ∃ B : ℕ → Finset ℂ, (∀ i ∈ I, B i ⊆ O) ∧ a.Safe I B (b+4*k) ∧
      (I.card-4)*O.card ≤ 2*∑ i ∈ I, (B i).card := by
  induction k generalizing O with
  | zero =>
    rw [zero_add,one_mul] at hk
    exact a.all_safe (fun q _ => (card_le_card (locus_subset O q)).trans hk) I 0
  | succ k ih =>
    by_cases h : ∀ q : Coeff, q ≠ 0 → (locus O q).card ≤ b
    · exact a.all_safe h I _
    push Not at h
    obtain ⟨q,hq,h⟩ := h
    have he := card_sdiff_add_card_eq_card (locus_subset O q)
    have hn : (O \ locus O q).card ≤ (k+1)*b := by rw [Nat.succ_mul] at hk; omega
    obtain ⟨B,hB,hc,ht⟩ := ih (sdiff_subset.trans ho) (hf.restrict sdiff_subset) hn
    refine ⟨_,a.augment_sub hB (locus_subset O q) q,?_,?_⟩
    · rw [Nat.mul_succ,←add_assoc]
      exact a.augment_safe hI ho hc q
    rw [a.augment_count hB q,mul_add]
    have hv := Nat.mul_le_mul_right (locus O q).card (a.allowance hI hs hq
      (hf q hq (card_pos.mp (by omega))))
    rw [mul_assoc] at hv
    exact (show (I.card-4)*O.card = (I.card-4)*(O \ locus O q).card +
      (I.card-4)*(locus O q).card by rw [←mul_add,he]).le.trans (Nat.add_le_add ht hv)

end Scene

end Views

end Directions
