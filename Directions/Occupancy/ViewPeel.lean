module

public import Directions.Occupancy.ViewEnergy

/-!
# Removing large conics while keeping the observations outside their anchor sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {R : Finset ℝ} {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

namespace Scene

variable (a : Scene S P R) {B : ℕ → Finset ℂ} {q r : Coeff}

def avoid (I : Finset ℕ) (q : Coeff) := I.filter fun i => eval (a.g.v i) q ≠ 0

def Free (I : Finset ℕ) (O : Finset ℂ) :=
  ∀ q : Coeff, q ≠ 0 → (locus O q).Nonempty → I.card-4 ≤ 2*(a.avoid I q).card

theorem Free.restrict {a : Scene S P R} (h : a.Free I O) (hs : A ⊆ O) : a.Free I A := by
  rintro q hq ⟨x,hx⟩
  exact h q hq ⟨x,mem_filter.mpr ⟨hs (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩⟩

def extend (B : ℕ → Finset ℂ) (T : Finset ℂ) (q : Coeff) (i : ℕ) :=
  B i ∪ (if eval (a.g.v i) q ≠ 0 then T else ∅)

theorem extend_sub (h : ∀ i ∈ I, B i ⊆ O \ A) (hs : A ⊆ O) (q : Coeff) :
    ∀ i ∈ I, a.extend B A q i ⊆ O := by
  intro i hi
  refine union_subset ((h i hi).trans sdiff_subset) ?_
  split_ifs
  · exact hs
  exact empty_subset _

theorem extend_sparse (hg : General P) (ho : O ⊆ P) (h : a.Sparse I B b) (q : Coeff) :
    a.Sparse I (a.extend B (locus O q) q) (b+4) := by
  intro i hi r hr he
  by_cases ht : eval (a.g.v i) q = 0
  · rw [extend,ite_eq_right (not_not.mpr ht),union_empty]
    exact (h i hi r hr he).trans (Nat.le_add_right ..)
  rw [extend,ite_eq_left ht,locus,filter_union]
  apply le_trans (card_union_le ..)
  refine Nat.add_le_add (h i hi r hr he) ?_
  let T := (locus O q).filter fun x => eval x r = 0
  exact limit (hg.mono ((locus_subset O q).trans ho)) (fun _ hx => (mem_filter.mp hx).2)
    (show T ⊆ locus O q from filter_subset ..) (on_conic.mpr ⟨r,hr,fun x hx =>
      (mem_insert.mp hx).elim (fun e => e ▸ he) (fun hx => (mem_filter.mp hx).2)⟩) ht

theorem extend_count (h : ∀ i ∈ I, B i ⊆ O \ A) (q : Coeff) :
    ∑ i ∈ I, (a.extend B A q i).card =
      (∑ i ∈ I, (B i).card)+(a.avoid I q).card*A.card := by
  have hc (i) (hi : i ∈ I) :
      (a.extend B A q i).card = (B i).card + if eval (a.g.v i) q ≠ 0 then A.card else 0 := by
    have hd : Disjoint (B i) A := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h i hi hx)).2
    unfold extend
    split_ifs
    · exact card_union_of_disjoint hd
    simp
  rw [sum_congr rfl hc,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,avoid]

end Scene

namespace Scene

variable (a : Scene S P R)

theorem all_rows (h : ∀ q : Coeff, q ≠ 0 → (locus O q).card ≤ b) (I : Finset ℕ) (k : ℕ) :
    ∃ B : ℕ → Finset ℂ, (∀ i ∈ I, B i ⊆ O) ∧ a.Sparse I B (b+4*k) ∧
      (I.card-4)*O.card ≤ 2*∑ i ∈ I, (B i).card := by
  refine ⟨fun _ => O,fun _ _ => Subset.refl _,fun _ _ q hq _ =>
    (h q hq).trans (Nat.le_add_right ..),?_⟩
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (by omega)

theorem peel (hg : General P) (ho : O ⊆ P) (hf : a.Free I O) (hk : O.card ≤ (k+1)*b) :
    ∃ B : ℕ → Finset ℂ, (∀ i ∈ I, B i ⊆ O) ∧ a.Sparse I B (b+4*k) ∧
      (I.card-4)*O.card ≤ 2*∑ i ∈ I, (B i).card := by
  induction k generalizing O with
  | zero =>
    rw [zero_add,one_mul] at hk
    exact a.all_rows (fun q _ => (card_le_card (locus_subset O q)).trans hk) I 0
  | succ k ih =>
    by_cases h : ∀ q : Coeff, q ≠ 0 → (locus O q).card ≤ b
    · exact a.all_rows h I _
    push Not at h
    obtain ⟨q,hq,h⟩ := h
    have he := card_sdiff_add_card_eq_card (locus_subset O q)
    have hn : (O \ locus O q).card ≤ (k+1)*b := by rw [Nat.succ_mul] at hk; omega
    obtain ⟨B,hB,hc,ht⟩ := ih (sdiff_subset.trans ho) (hf.restrict sdiff_subset) hn
    refine ⟨_,a.extend_sub hB (locus_subset O q) q,?_,?_⟩
    · rw [Nat.mul_succ,←add_assoc]
      exact a.extend_sparse hg ho hc q
    rw [a.extend_count hB q,mul_add]
    have hv := Nat.mul_le_mul_right (locus O q).card (hf q hq (card_pos.mp (by omega)))
    rw [mul_assoc] at hv
    exact (show (I.card-4)*O.card = (I.card-4)*(O \ locus O q).card +
      (I.card-4)*(locus O q).card by rw [←mul_add,he]).le.trans (Nat.add_le_add ht hv)

end Scene

end Views

end Directions
